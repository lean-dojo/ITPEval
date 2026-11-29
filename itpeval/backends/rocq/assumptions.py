"""Capture the selected theorem's native Print Assumptions report separately from compiler output."""
import re


def capture(staged_entry, offset, target, report):
    # Rocq appends .out to the Redirect stem and doubles embedded quotes in strings.
    # Insert only into this private copy, at the reviewed observer's module scope.
    stem = str(report.resolve().with_suffix("")).replace('"', '""')
    command = f'\nRedirect "{stem}" Print Assumptions {target}.\n'.encode()
    with staged_entry.open("r+b") as entry:
        entry.seek(offset)
        suffix = entry.read()
        entry.seek(offset)
        entry.write(command)
        entry.write(suffix)


def read_report(report, limit):
    if not report.is_file():
        return None
    with report.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        return None
    try:
        lines = data.decode("utf-8").strip().splitlines()
    except UnicodeDecodeError:
        return None
    if lines == ["Closed under the global context"]:
        return set()
    headers = {"Axioms:", "Section Variables:"}
    if not lines or lines[0] not in headers:
        return None
    sections = {}
    for line in lines:
        if line in headers:
            if line in sections:
                return None
            entries = sections[line] = []
        elif line.strip():
            if line[0].isspace():
                if not entries:
                    return None
                entries[-1].append(line.strip())
            else:
                entries.append([line])
    names = set()
    for entries in sections.values():
        if not entries:
            return None
        for entry in entries:
            match = re.match(r"^([\w.']+)\s+:\s*\S", " ".join(entry))
            if not match:
                return None
            names.add(match[1])
    return names
