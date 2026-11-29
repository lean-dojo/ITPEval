"""Command-line options for drafting and checking one native statement."""
import shlex
import sys
from pathlib import Path

from itpeval.drafting.formats import PROVER_DISPLAY
from itpeval.drafting.models import drafting_model
from itpeval.languages import EXTENSION, PROVERS
from itpeval.statements import statement_error, write_draft


def model_options(parser):
    parser.add_argument("--model", help="hosted model label or local model ID (or set ITPEVAL_MODEL)")
    parser.add_argument("--max-tokens", type=int, help="maximum tokens to generate in one draft")
    parser.add_argument("--base-url", help="OpenAI-compatible server URL (or set ITPEVAL_BASE_URL)")


def add_commands(subparsers):
    command = subparsers.add_parser(
        "formalize", help="formalize English, translate a declaration, or check a native statement",
        description="Choose a prover, then supply an English file, --text 'claim', or --check FILE.",
        epilog="Example: itpeval formalize metamath --text 'Every object is equal to itself.'",
    )
    targets = command.add_subparsers(dest="prover", required=True)
    for prover in sorted(EXTENSION):
        parser = targets.add_parser(prover, help=f"write or check a {PROVER_DISPLAY[prover]} statement")
        inputs = parser.add_mutually_exclusive_group(required=True)
        inputs.add_argument("file", nargs="?", type=Path, help="English text or native source file")
        inputs.add_argument("--text", help="English claim to formalize")
        inputs.add_argument("--check", metavar="FILE", type=Path, help="check an existing statement without a model")
        model_options(parser)
        parser.add_argument("--from", dest="source_prover", choices=PROVERS, help="translate a native source file")
        parser.add_argument("--main", help="source theorem name when translating from a project file")
        parser.add_argument("--output", type=Path, help="new native file (defaults to the input stem or 'statement')")
        parser.set_defaults(func=formalize)


def _check(prover, path, prefix):
    diagnostic = statement_error(prover, path, prefix)
    if diagnostic:
        print(diagnostic, file=sys.stderr)
        return 1
    print(f"Native statement check passed: {path}\nProof and correspondence to the source remain unverified.")
    return 0


def formalize(args):
    prefix = Path(args.prefix).expanduser().resolve()
    if args.check:
        if args.output or args.model or args.base_url or args.source_prover or args.main or args.max_tokens is not None:
            raise ValueError("use --check with just the existing native file")
        return _check(args.prover, args.check.expanduser(), prefix)
    if args.source_prover and not args.file:
        raise ValueError("use --from with a file containing the source declaration")
    if args.main and not args.source_prover:
        raise ValueError("use --main with --from and a native source file")
    source = args.file.expanduser() if args.file else None
    claim = source.read_text(encoding="utf-8") if source else args.text
    extension = EXTENSION[args.prover]
    path = args.output.expanduser() if args.output else (source or Path("statement")).with_suffix(extension)
    if path.suffix != extension:
        raise ValueError(f"use a {extension} output file for {args.prover}")
    write_draft(args.prover, claim, path, drafting_model(args.model, args.base_url), source_prover=args.source_prover,
                theorem=args.main or (source.stem if source else None), max_tokens=args.max_tokens)
    print(f"Draft saved: {path}", flush=True)
    status = _check(args.prover, path, prefix)
    if status:
        print(f"Edit the draft, then run {shlex.join(['itpeval', 'formalize', args.prover, '--check', str(path)])}",
              file=sys.stderr)
    return status
