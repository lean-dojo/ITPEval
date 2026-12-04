# Agda adapter

Files:
- `install.sh`: installs or links `agda` under `ITPEVAL_PREFIX/agda` and links it into `ITPEVAL_PREFIX/bin/agda`.
- `check.sh`: typechecks `hello/Hello.agda`.
- `hello/Hello.agda`: minimal module used for the smoke test.

Notes:
- The installer uses a system Agda package from `dnf` when available; otherwise it builds Agda with GHCup and Cabal.
