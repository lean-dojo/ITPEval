"""Bundled prover IDs and the filenames people use in their projects."""

# The first suffix is what we write for a new statement. A port also scans the
# other spellings, including literate Agda and ACL2 books named *.lisp.
SOURCE_SUFFIXES = {
    "lean4": (".lean",), "rocq": (".v",), "isabelle": (".thy",), "hol-light": (".ml", ".hl"),
    "acl2": (".lsp", ".lisp", ".acl2"), "agda": (".agda", ".lagda", ".lagda.md"), "hol4": (".sml",),
    "metamath": (".mm",), "mizar": (".miz",), "pvs": (".pvs",),
}
PROVERS = tuple(SOURCE_SUFFIXES)
EXTENSION = {prover: suffixes[0] for prover, suffixes in SOURCE_SUFFIXES.items()}
