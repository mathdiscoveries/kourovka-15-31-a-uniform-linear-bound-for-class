# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification for Kourovka 15.31 partial class bounds. | Sections 5, 8 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `inputs/lean/receipt.json`, of which the copy here differs, see Checksums

These files belong to the edition 2026-12-26-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `a3b802876d08b4cc7c180cd1542548539e0d13edfc2af599159825210a0497d0`; of this copy: `dae7d1e805abcf909b615bee95b2c307353fd53a183638db6b4f04ce15ceaa21`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `4338a7cc97a14810316987e4ecc970ded38f64d3d8decbdb5b28a5022eb72405`; of this copy: `796d4cacfbb4449b40e814ae7e9b09741134e97b6565bca6c82f557e4578ea94`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `e430c0312103ca118a1d0c338c591daa27e20c29981dd68ebac2a6546cca54e5`; of this copy: `dae7d1e805abcf909b615bee95b2c307353fd53a183638db6b4f04ce15ceaa21`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `3ea418ba8fe5526d7c98f4dc033d1d4d068421ecf09407d5cd7cde22be403b99`; of this copy: `0a3de717eb5baca69e46b33ff6b8b14ae551ad1bfac37478c9e75c5e27d1edb4`.
