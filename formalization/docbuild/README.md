# AOCM API reference

This isolated Lake package pins doc-gen4 to AOCM's Lean version without changing
the main library's dependencies. `Export.lean` renders the compiled environment
with upstream `moduleToHtml` and `htmlOutputIndex`; the published reference keeps
native layout, assets, module navigation, search and instance lists. Imported
library declarations link to mathlib. Export preparation resolves external and
generated-helper links.

Use the [maintainer publication procedure](../../.github/MAINTAINERS.md#local-publication)
for initial setup. This package reuses matching library dependencies; its own
manifest pins documentation dependencies. Do not change the library pins for
website work. To regenerate from committed, reviewed sources, run from the root:

```sh
npm run export:api --prefix website
```

The ignored archive `website/reference/api.tar.gz` and manifest identify source
and output hashes. Website builds reject stale inputs and publish the reference
under `documentation/`, checking assets against doc-gen4's originals. The
[full-library audit](../../.github/MAINTAINERS.md#verification-operations) also
includes declarations omitted from the reader-facing reference.
