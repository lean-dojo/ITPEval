# Document revisions

<span id="manage-document-revisions"></span>

`DocumentSession(task, prepared)` checks source edits across all ten built-in provers. `submit(handle, candidate)` returns a revision handle and evidence. `reset()` starts a new generation and invalidates old handles, `replay(candidates)` resets and checks a sequence of edits, and `finalize(handle)` runs a fresh check. [Native goal sessions](native-interaction.md)

## Submit a complete document

`verify_document(task, document, prepared=prepared)` accepts a UTF-8 string or bytes containing the complete entrypoint. The service supplies its locked sibling files. To submit the entire file set, pass `Artifact.from_files(entrypoint, files)`, where `files` maps project-relative names to bytes. The submission must preserve the [task's fixed source boundaries](../../reference/task-manifests.md#submitting-a-document-revision).

The service extracts the proof from its slot and applies the same native target checks as `verify`. Evidence includes `submitted_artifact:<id>` in `evidence_references`; after a native check, `artifact_id` identifies the assembled checker input. A changed target, missing declaration, added assumption or changed sibling produces `not_run`, `policy_rejected` and `target_preservation="violated"`, with the submitted artifact's ID. An authorized empty slot produces `incomplete`.

`DocumentSession.submit_document(handle, document)` records each whole-document submission as a revision, including policy rejections. `finalize(handle)` verifies that exact revision again. `replay_documents(documents)` resets the session and returns observations in submission order. A subsequent `submit(handle, candidate)` switches back to fragment input.

The CLI accepts either form through `verify-task --document-file FILE` or `verify-task --artifact-json BUNDLE.json`.

## Fork and save a document

Call `fork(handle)` to try an alternate edit while keeping the original revision. Save `checkpoint(handle)` to resume from another process with the same prepared environment.

```python
import json
from pathlib import Path

from itpeval.backends.projects import build_task
from itpeval.environments import load_project
from itpeval.runtime.sessions import DocumentCheckpoint, DocumentSession

# Open the same task you would give to verify-task.
project = load_project(Path("path/to/lock.json"))
task = build_task(project)
session = DocumentSession(task, project)
original, evidence = session.submit(session.handle, task.allowed_edits[0])

# Try a second candidate without changing the original revision.
branch = session.fork(original)
branch.submit(branch.handle, task.allowed_edits[1])

# A fresh worker can read this JSON and replay the saved revision.
path = Path("proof-checkpoint.json")
path.write_text(json.dumps(session.checkpoint(original).to_dict()), encoding="utf-8")
checkpoint = DocumentCheckpoint.from_dict(json.loads(path.read_bytes()))
restored, replayed = DocumentSession.from_checkpoint(task, project, checkpoint)
print(replayed.task_success)
```

A checkpoint stores the submission, task ID and environment ID. Restoring it checks the saved input again. [Proof task format](../../reference/task-manifests.md)
