"""Locate authored PVS strategies and replay each theory against its locked sources."""
import re
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory


_NAME = rb"[A-Za-z][\w?'-]*"
_HEADER = re.compile(rb"(" + _NAME + rb")[ \t]*:[ \t]*PROOF[ \t]*", re.I)
_QED = re.compile(rb"QED(?:[ \t]+(" + _NAME + rb"))?[ \t]*", re.I)
_INLINE = re.compile(rb"^[ \t]*%\|-[ \t]?")


def _prooflite(raw, inline):
    blocks, duplicate = {}, set()
    name, offset = None, 0
    for line in raw.splitlines(keepends=True):
        text = line.strip()
        prefix = _INLINE.match(line)
        if inline:
            text = line[prefix.end():].strip() if prefix else b""
            if prefix is None:
                name = None
        head, tail = _HEADER.fullmatch(text), _QED.fullmatch(text)
        if head:
            name, first = head[1].decode(), offset
        elif tail and name:
            if tail[1] is None or tail[1].decode() == name:
                stop = offset + len(line.rstrip(b"\r\n"))
                if name in blocks:
                    duplicate.add(name)
                blocks[name] = (first, stop)
            name = None
        offset += len(line)
    return {name: span for name, span in blocks.items() if name not in duplicate}


# The archived PVS proof format is a Lisp list. Read byte ranges without
# evaluating the reader or rewriting the user's strategy text.
_LISP = re.compile(rb'\s+|;[^\n]*|"(?:\\.|[^"\\])*"|\|(?:\\.|[^|\\])*\||[()]|[^\s();"|#]+', re.S)


def _items(raw, start, end):
    items, depth, pos = [], 0, start
    while pos < end:
        token = _LISP.match(raw, pos, end)
        if token is None:
            raise ValueError("unsupported saved-proof reader syntax")
        val = token[0]
        if val == b"(":
            if not depth:
                first = pos
            depth += 1
        elif val == b")":
            depth -= 1
            if depth < 0:
                raise ValueError("unbalanced saved proof")
            if not depth:
                items.append((first, token.end()))
        elif not depth and not val.isspace() and not val.startswith(b";"):
            items.append((pos, token.end()))
        pos = token.end()
    if depth:
        raise ValueError("unterminated saved proof")
    return items


def _saved(raw, theory):
    def fields(span):
        a, b = span
        return _items(raw, a + 1, b - 1) if raw[a:a + 1] == b"(" else []

    def value(span):
        return raw[slice(*span)]

    result, seen, duplicate = {}, set(), set()
    for form in _items(raw, 0, len(raw)):
        parts = fields(form)
        if not parts or value(parts[0]) != b"|" + theory.encode() + b"|":
            continue
        for entry in parts[1:]:
            cols = fields(entry)
            if not cols:
                continue
            symbol = re.fullmatch(rb"\|(" + _NAME + rb")\|", value(cols[0]))
            if not symbol:
                continue
            name = symbol[1].decode()
            if name in seen:
                duplicate.add(name)
            seen.add(name)
            if len(cols) != 3 or value(cols[1]) != b"0":
                continue
            alternate = fields(cols[2])
            if len(alternate) < 4 or not fields(alternate[3]):
                continue
            result[name] = alternate[3]
    return {name: span for name, span in result.items() if name not in duplicate}


def _replay(ctx, path, theory, mode, raw, blocks, names, tccs):
    with TemporaryDirectory(dir=ctx.root.parent) as tmp:
        work = Path(tmp)
        for src in ctx.prepared.project.rglob("*.pvs"):
            dst = work / src.relative_to(ctx.prepared.project)
            dst.parent.mkdir(parents=True, exist_ok=True)
            # The chosen strategy has to be the only proof available to PVS.
            dst.write_bytes(b"".join(line for line in src.read_bytes().splitlines(keepends=True)
                                     if not _INLINE.match(line)))
        directory = work / Path(path).parent
        if mode == "saved":
            (directory / Path(path).with_suffix(".prf").name).write_bytes(raw)
        else:
            scripts = []
            for name in sorted(names | tccs):
                if name in blocks:
                    block = raw[slice(*blocks[name])]
                    if mode == "inline":
                        block = b"".join(_INLINE.sub(b"", line, count=1) for line in block.splitlines(keepends=True))
                    scripts.append(block)
            (directory / (theory + ".prl")).write_bytes(b"\n".join(scripts) + b"\n")
        requested = names | tccs
        target = str(directory) + "@" + theory + "." + ":".join(sorted(requested))
        # Use a separate receipt directory so a project cannot supply an old summary.
        receipts = work / "receipts"
        receipts.mkdir()
        cmd = [ctx.prepared.prefix / "pvs/bin/proveit", "-f", "--disable-oracles",
               "--no-scripts" if mode == "saved" else "--scripts", "-d", receipts, "-o", "checked", target]
        # proveit returns 142 for a finished run with one or more open goals.
        # Its fresh summary still identifies the individual formulas it closed.
        ctx.run(cmd, env={"PVS_LOG_DIR": str(receipts), "PVSMINUSQ": "t"}, exit_codes=(0, 142))
        summary = (receipts / "checked.summary").read_text()
        header = re.findall(r"^ Proof summary for formulas \(([^()]*)\) in theory (\S+)\s*$", summary, re.M)
        totals = re.findall(r"^Grand Totals:\s+(\d+) proofs?, (\d+) attempted, (\d+) succeeded", summary, re.M)
        proved = set(re.findall(r"^\s*([\w?'-]+)\.{2,}proved - complete\b", summary, re.M))
        if (len(header) != 1 or header[0][1] != theory or set(header[0][0].split()) != requested
                or len(totals) != 1 or tuple(map(int, totals[0])) != (len(requested), len(requested), len(proved))
                or not proved <= requested or not tccs <= proved):
            return set()
        return names & proved


def collect(ctx, files, formulas, obligations):
    by_path = defaultdict(list)
    for theory, path in files.items():
        by_path[path].append(theory)
    for theory, declarations in formulas.items():
        path = files[theory]
        if not re.fullmatch(_NAME, theory.encode()):
            continue
        remaining = {name for name, rows in declarations.items() if len(rows) == 1 and re.fullmatch(_NAME, name.encode())}
        tccs = obligations[theory]
        if not all(re.fullmatch(_NAME, n.encode()) for n in tccs):
            continue
        for mode, file in (("inline", Path(path)), ("prooflite", Path(path).with_name(theory + ".prl")),
                           ("saved", Path(path).with_suffix(".prf"))):
            if not remaining or not (ctx.prepared.project / file).is_file() or (mode == "inline" and len(by_path[path]) != 1):
                continue
            proof_path = file.as_posix()
            raw = ctx.source(proof_path)
            try:
                blocks = _saved(raw, theory) if mode == "saved" else _prooflite(raw, mode == "inline")
                names = remaining.intersection(blocks)
                if not names:
                    continue
                proved = _replay(ctx, path, theory, mode, raw, blocks, names, tccs)
            except (ValueError, OSError) as exc:
                ctx.notes["skipped"].append(f"{theory}: {mode} proof replay unavailable: {exc}")
                continue
            for name in sorted(names - proved):
                ctx.notes["skipped"].append(f"{theory}.{name}: {mode} replay did not close the formula and theory TCCs")
            for name in sorted(proved):
                key, first, last = declarations[name][0]
                start, stop = blocks[name]
                ctx.library_proof(key, path, first, start, stop, last, kind="saved_proof" if mode == "saved" else "prooflite",
                                  proof_path=proof_path, use_type=True, checking_status="proof_replayed",
                                  details={"theory": theory, "formula": name, "proved_tccs": sorted(tccs), "origin": mode})
            remaining -= proved
