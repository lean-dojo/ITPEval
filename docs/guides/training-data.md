# Training datasets

What do you want your model to learn? For a model that writes a theorem’s entire proof, start with [proofs from a library](extract-and-build-a-dataset.md). For a model that repairs a failed proof, keep the [first attempt and the edit that passed](verification-and-learning/check-and-replay.md#save-and-replay-an-episode). You can [collect either on Slurm](../runtime/slurm.md#collect-training-data).

- <span id="choose-a-dataset-for-your-task"></span><span id="keep-related-examples-together"></span>[Choose a dataset](training-data/choose-a-view.md) by training task and assign splits.
- <span id="export-a-native-dataset"></span><span id="export-native-goal-and-action-data"></span>[Export JSONL or Parquet](training-data/export-a-dataset.md) from library bundles and proof episodes.
- <span id="load-the-rows-in-hugging-face"></span>[Load the rows in Hugging Face](training-data/load-datasets.md).
- <span id="export-the-translation-benchmark"></span>[Export the formalization and translation benchmark](training-data/export-the-benchmark.md).
