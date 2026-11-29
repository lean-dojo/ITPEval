"""Print a hash-pinned pip requirement for a local ITPEval wheel."""

import argparse
import hashlib
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    parser.add_argument("--extras", default="")
    args = parser.parse_args()
    wheel = args.wheel.resolve()
    digest = hashlib.sha256(wheel.read_bytes()).hexdigest()
    name = f"itpeval[{args.extras}]" if args.extras else "itpeval"
    print(f"{name} @ {wheel.as_uri()}#sha256={digest}")


if __name__ == "__main__":
    main()
