# Erdős Problem 1162 source provenance

The 1,114 Lean modules in this directory are taken from the `Erdos1162/`
directory of
[plasma-ai/erdos-1162](https://github.com/plasma-ai/erdos-1162/tree/06da04c85f98077d6ae3e5393f5b7a9915169efa)
at commit `06da04c85f98077d6ae3e5393f5b7a9915169efa` (2026-12-04), by Ryan
Pettry (Plasma AI). They are the import closure of the `Erdos1162` modules
that this project's own modules import, not the whole directory, which has
1,137 modules. They are distributed under the Apache License 2.0, whose full
text is in [LICENSE](LICENSE). The modules and the license are byte-for-byte
copies. Lake keeps the upstream `Erdos1162` module paths.

Amir Sarid's manuscript
[*Precise asymptotics for subgroups of the symmetric group: The critical model, section capacity, and global reduction*](https://github.com/aimir/symmetric-subgroup-asymptotics/blob/b1f33ddf5ce490475e4e915dc7b635d1a2d2fc84/paper/main.pdf)
gives the explicit leading term for the number of subgroups of the symmetric
group and an exponentially small relative error bound. The vendored Lean
proof establishes the counting asymptotic with that leading term. It follows
Sarid's mathematics and, in places, the statements and names of lemmas in his
Lean formalization. The Erdős Problem 1162 repository records the roles of
GPT-6.2 Sol, GPT-6.2 Astra, Qwen4 Max, Claude Opus 5.5, and Claude Fable 5.2.
