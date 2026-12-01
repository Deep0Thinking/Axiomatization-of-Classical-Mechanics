---
title: Paper
description: The manuscript.
permalink: /paper.html
---
## {{ site.title }}

[{{ site.author }}]({{ site.author_url }}) · Preprint · {{ site.data.paper.date }}

[Current manuscript (PDF)]({{ '/output/pdf/aocm.pdf' | relative_url }}) · [Verification records]({{ '/verification.json' | relative_url }}) · [Archived v1 (Hexagon)](https://hexagonmath.org/2611.01453v1)

Copyright 2026 {{ site.author }}. Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

### Abstract

{{ site.data.paper.abstract }}

<details class="paper-citation">
<summary>Cite this work</summary>
<p>Cite the manuscript revision you used.</p>
<pre><code>{{ site.data.paper.bibtex | escape }}</code></pre>
</details>
