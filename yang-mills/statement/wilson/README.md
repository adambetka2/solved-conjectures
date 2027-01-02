# Wilson and Wightman inputs

[Yang–Mills](../../README.md) · [Lean sources](YangMills/) · [Local hashes](sources.tsv) · [Apache 2.0](../clay-statement/LICENSE) · [Attribution](../clay-statement/NOTICE)

These 18 modules come from [OpenAI-YM-20261104 at c1bb5a5](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills). Each local copy omits code comments and normalizes whitespace. The [compatibility step](../../../scripts/audit.py) updates the multilinear map interface in a temporary directory when compiling the shift hierarchy.

Run `sh scripts/wightman.sh` and `sh scripts/openai_continuum.sh` at the repository root. Both [check the input hashes](../../../scripts/wilson_source.sh) before compiling. To compare against an unmodified upstream checkout, supply its Lean directory as the sole argument. The [hierarchy manifest](../../../scripts/shift_hierarchy.tsv) lists the original hashes for the optional shift modules.
