# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification for Kourovka 15.31 partial class bounds. | Sections 5, 8 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `inputs/lean/receipt.json`, of which the copy here differs, see Checksums

These files belong to the edition 2026-12-30-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `685597877395ac83dda0cff46b7019ecb102946246dceaef43845815072d0de1`; of this copy: `0fc72841a9cfe0753a00590b36339956d640de31b7d8d3d0dba956e01c932f85`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b9dede89acc279d7aee55551ec1584fb7322e4310ffea31172c5513839bdc7fa`; of this copy: `d9fc5ee1681afb183c40e38520febfc68aa850e2fba9e373c0c7b5e9b8eccf9e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `714e4aa5c620ba9afc12338c1b7ba6e3d564610d813c38ec22788444ef571ed6`; of this copy: `0fc72841a9cfe0753a00590b36339956d640de31b7d8d3d0dba956e01c932f85`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `5207dd3a46a164f853fbf6845d935e90713afb62d6bf8d0da97dfa6174188f05`; of this copy: `7358b1d6b05dfd164a39bc19d9354134389ba390501762f795d92b829a23835b`.
