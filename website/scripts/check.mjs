import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {runInNewContext} from 'node:vm';
import {site,base} from '../site.config.mjs';

const require=createRequire(import.meta.url);
// No canvas is used. Avoid an unrelated native canvas installation inherited
// from an ancestor node_modules directory during DOM-only checks.
try{require.cache[require.resolve('canvas')]={exports:{createCanvas:undefined},loaded:true};}catch{}
const {JSDOM,VirtualConsole}=require('jsdom');
const website=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const dist=path.join(website,'dist');
const read=file=>fs.readFileSync(path.join(dist,file),'utf8');
const project=JSON.parse(fs.readFileSync(path.join(website,'../formalization/status.json'),'utf8'));
assert.equal(project.edition,'aocm.pdf','Use the complete manuscript.');
const manuscript='output/pdf/aocm.pdf';
execFileSync('python3',['scripts/build_coverage.py','--check'],{cwd:path.resolve(website,'..'),stdio:'inherit'});
const pdf=JSON.parse(execFileSync('python3',['-c',`
import json,sys
from pypdf import PdfReader
reader=PdfReader(sys.argv[1])
print(json.dumps({'pages':len(reader.pages),'destinations':{
 name:reader.get_destination_page_number(destination)+1
 for name,destination in reader.named_destinations.items()
 if reader.get_destination_page_number(destination) is not None}}))
`,path.join(dist,manuscript)],{encoding:'utf8'}));
function checkPaperDestination(page,destination,description){
  assert(Number.isInteger(page)&&page>=1&&page<=pdf.pages,`Invalid manuscript page: ${description}`);
  assert.equal(pdf.destinations[destination],page,`Wrong manuscript destination: ${description}`);
}
const api=JSON.parse(fs.readFileSync(path.join(website,'_data/api.json'),'utf8'));
const apiManifest=JSON.parse(fs.readFileSync(path.join(website,'reference/manifest.json'),'utf8'));
const blueprintManifest=JSON.parse(fs.readFileSync(path.join(website,'reference/blueprint-manifest.json'),'utf8'));
const blueprintSource=JSON.parse(fs.readFileSync(path.join(website,'../formalization/verso/source-manifest.json'),'utf8'));
const fixed=new Set(['index.html','paper.html','coverage.html','favicon.svg','verification.json','.nojekyll','assets/css/style.css','assets/project.css','assets/coverage.js','assets/cayman-LICENSE.txt',manuscript,...Object.keys(blueprintManifest.files).map(f=>'blueprint/'+f),...Object.keys(apiManifest.files).map(f=>'documentation/'+f)]);
const verification=JSON.parse(read('verification.json'));
assert.equal(verification.sourceRepository,blueprintManifest.sourceRepository);
assert.equal(verification.sourceRevision,execFileSync('git',['rev-parse','HEAD'],{cwd:path.resolve(website,'..'),encoding:'utf8'}).trim());
for(const [key,file] of Object.entries({lean:'formalization/validation/last-run.json',axioms:'formalization/validation/axioms.json',architecture:'formalization/validation/architecture.json',comparator:'formalization/validation/comparator.json',paper:'paper/validation.json'}))
  assert.deepEqual(verification[key],JSON.parse(fs.readFileSync(path.join(website,'..',file),'utf8')),`Stale published verification: ${key}`);
assert.equal(verification.comparator.result,'pass');
const files=fs.readdirSync(dist,{recursive:true}).filter(file=>fs.statSync(path.join(dist,file)).isFile());
for(const file of files)assert(fixed.has(file),`Unexpected published file: ${file}`);
for(const file of fixed)assert(files.includes(file),`Missing published file: ${file}`);
// Cached declaration previews can retain another checkout's source URLs.
// Check text assets too: some links appear only when a hover panel is opened.
const sourceLinkPattern=/(https:\/\/github\.com\/[\w.-]+\/[\w.-]+\/blob\/[0-9a-f]{40})\/formalization\/AOCM(?:\/|\.lean)/g;
for(const file of files.filter(file=>/^(?:blueprint|documentation)\//.test(file)&&/\.(?:html|json|js|mjs|bmp)$/.test(file))){
  const text=read(file);
  const revision=file.startsWith('blueprint/')?blueprintManifest.sourceRevision:apiManifest.revision;
  const expected=`${blueprintManifest.sourceRepository}/blob/${revision}`;
  for(const match of text.matchAll(sourceLinkPattern))
    assert.equal(match[1],expected,`Noncanonical AOCM source link: ${file}`);
  assert(!/\/(?:Users|home)\/[A-Za-z0-9_.-]+\//.test(text.replaceAll('/home/web_user/','/virtual/')),
    `Host-local path in documentation: ${file}`);
}
// JSDOM 21 cannot parse all modern selectors in native Verso stylesheets.
// Browser rendering is checked separately; keep other DOM failures fatal.
const parsingConsole=new VirtualConsole();
parsingConsole.on('jsdomError',error=>{if(error.type!=='css parsing')throw error;});
// Retain anchor sets and small summaries, never all JSDOM documents. Native
// documentation is large enough to exceed the CI heap if every page stays live.
const pages=new Map();
const anchorLinks=[];
const blockHeadings=new Map();
const blockPaperLinks=new Map();
const modulePaths=new Set(api.modules.map(module=>module.path));
const katexContext={module:{exports:{}}};katexContext.exports=katexContext.module.exports;
runInNewContext(read('blueprint/-verso-data/katex/katex.js'),katexContext);
let mathCount=0,proofCount=0,remarkCount=0;
function localFile(url){
  assert.equal(url.origin,site);
  assert(url.pathname.startsWith(base),`Link escapes GitHub Pages base path: ${url}`);
  const relative=decodeURIComponent(url.pathname.slice(base.length)).replace(/\/{2,}/g,'/');
  return relative.endsWith('/')?relative+'index.html':relative||'index.html';
}
for(const file of files.filter(file=>file.endsWith('.html'))){
  const dom=new JSDOM(read(file),{url:site+base+file,virtualConsole:parsingConsole});
  try{
    const doc=dom.window.document;
    assert.equal(doc.documentElement.lang,'en',`Document language: ${file}`);
    if(!file.startsWith('blueprint/')&&!file.startsWith('documentation/'))assert.equal(doc.querySelectorAll('h1').length,1);
    if(!['documentation/navbar.html','documentation/find/index.html'].includes(file))assert.equal(doc.querySelectorAll('main').length,1,`Main landmark: ${file}`);
    const ids=[...doc.querySelectorAll('[id]')].map(e=>e.id);
    assert.equal(new Set(ids).size,ids.length,`Duplicate anchor in ${file}`);
    pages.set(file,new Set(ids));
    for(const element of doc.querySelectorAll('[href],[src]')){
      const link=element.getAttribute('href')??element.getAttribute('src');
      const url=new URL(link,element.tagName==='BASE'?site+base+file:doc.baseURI);
      if(url.origin!==site)continue;
      const linked=localFile(url);
      assert(files.includes(linked),`${file}: missing link ${link}`);
      if(linked.endsWith('.pdf')){
        assert.equal(linked,manuscript,`${file}: all paper links use the complete manuscript`);
        if(url.hash){
          const page=new URLSearchParams(url.hash.slice(1)).get('page');
          assert(page&&/^[1-9]\d*$/.test(page)&&Number(page)<=pdf.pages,`${file}: invalid manuscript page ${link}`);
        }
      }
      if(url.hash&&url.hash!=='#top'&&!url.hash.includes('='))
        anchorLinks.push({file,target:linked,id:decodeURIComponent(url.hash.slice(1)),link});
    }
    if(!file.startsWith('documentation/'))assert(!doc.querySelector('script[src^="http"],link[rel="stylesheet"][href^="http"]'),`External runtime asset: ${file}`);
    assert(!doc.querySelector('a[href*="companion-notes"]'),`Internal companion link in ${file}`);
    assert(!doc.querySelector('.site-footer-credits'),`Theme attribution remains in ${file}`);
    if(file==='index.html')assert.equal(doc.querySelectorAll('script').length,0,'Homepage needs no client JavaScript');
    if(['paper.html','coverage.html'].includes(file))assert(!doc.querySelector('.page-header .project-tagline'),'Inner pages have no redundant subtitle.');
    if(modulePaths.has(file)){
      assert(doc.querySelector('.navframe'),'Native module sidebar missing.');
      assert(doc.querySelector('#search_form'),'Native search missing.');
      assert(!doc.querySelector('.page-shell,.lean-reference,link[href*="_astro"]'),'Custom documentation layout must not be reintroduced.');
    }
    if(file.startsWith('blueprint/')){
      for(const math of doc.querySelectorAll('.math.inline,.math.display,.bp_math.inline,.bp_math.display')){
        assert.doesNotThrow(()=>katexContext.module.exports.renderToString(math.textContent,{throwOnError:true,displayMode:math.classList.contains('display'),strict:'ignore'}),`Invalid math in ${file}`);
        mathCount++;
      }
    }
    if(file.startsWith('blueprint/chapter-')){
      proofCount+=doc.querySelectorAll('.aocm-proof').length;
      remarkCount+=[...doc.querySelectorAll('.aocm-block-heading')].filter(h=>h.textContent.trim()==='Remark').length;
      blockHeadings.set(file,new Map([...doc.querySelectorAll('[id^="paper-"]')].map(node=>[node.id,node.querySelector('.aocm-block-heading')?.textContent])));
      blockPaperLinks.set(file,new Map([...doc.querySelectorAll('[id^="paper-"]')].map(node=>[node.id,node.querySelector('.aocm-links a[href*="/output/pdf/"]')?.href])));
    }
  }finally{dom.window.close();}
  // Let JSDOM finish window cleanup before parsing another large document.
  await new Promise(resolve=>setImmediate(resolve));
}
for(const {file,target,id,link}of anchorLinks)
  if(pages.has(target))assert(pages.get(target).has(id),`${file}: missing anchor ${link}`);
assert.equal(mathCount,blueprintSource.mathExpressions,'Every source mathematics expression must be present in the native reader.');
assert.equal(proofCount,blueprintManifest.proofs);
assert.equal(remarkCount,blueprintManifest.remarks);
const errors=[];const virtualConsole=new VirtualConsole();virtualConsole.on('jsdomError',e=>errors.push(e.message));
function interactive(file){
  const dom=new JSDOM(read(file),{runScripts:'outside-only',url:site+base+file,virtualConsole});
  for(const script of dom.window.document.querySelectorAll('script[type="module"]')){
    // Execute the actual emitted, self-contained bundles, not copies of source.
    const code=script.src?read(localFile(new URL(script.src))):script.textContent;
    // Preserve the independent scope of each real browser module.
    dom.window.eval(`(()=>{${code}\n})()`);
  }
  return dom;
}
// Native output is copied without replacing its renderer, graph, or progress UI.
for(const [file,expected] of Object.entries(blueprintManifest.files))
  assert.equal(createHash('sha256').update(fs.readFileSync(path.join(dist,'blueprint',file))).digest('hex'),expected,`Verso output changed: ${file}`);
const nativeBlueprint=JSON.parse(read('blueprint/-verso-data/blueprint-manifest.json'));
const nativeGraph=nativeBlueprint.graphs[0];
assert.equal(nativeGraph.nodes.length,blueprintManifest.declarations);
assert.equal(nativeGraph.edges.length,blueprintManifest.graphEdges);
{
const graphDom=new JSDOM(read('blueprint/Dependency-Graph/index.html'),{url:site+base+'blueprint/Dependency-Graph/index.html',virtualConsole:parsingConsole});
const graphPage=graphDom.window.document;
assert.equal(graphPage.querySelector('.bp_graph_view_select').value,'group','Open the lightweight graph overview first.');
const graphWorker=graphPage.querySelector('script[type="javascript/worker"][data-aocm-graph-worker]');
assert(graphWorker,'Graphviz worker must be configured.');
runInNewContext(graphWorker.nextElementSibling.textContent,{document:graphPage,URL});
assert.equal(graphWorker.getAttribute('src'),site+base+'blueprint/vendor/graphviz.umd.js','Resolve the worker URL against the document base, including the deployment subpath.');
const workerSource=JSON.parse(read('blueprint/vendor/hpcc-wasm-source.json'));
assert.equal(createHash('sha256').update(fs.readFileSync(path.join(dist,'blueprint/vendor/graphviz.umd.js'))).digest('hex'),workerSource.sha256,'Preserve the pinned upstream Graphviz worker bundle.');
const graphRuntime=read('blueprint/-verso-data/Commands/graph.mjs');
assert.equal((graphRuntime.match(/useWorker: true, tweenPaths: false, tweenShapes: false/g)||[]).length,2,'Main and preview graph layouts must use workers without tweening.');
assert(graphPage.querySelector('option[value="full"]'),'Keep the complete dependency graph accessible.');
graphDom.window.close();
}
for(const node of nativeGraph.nodes){
  const url=new URL(node.href,site+base+'blueprint/');
  assert(pages.get(localFile(url))?.has(decodeURIComponent(url.hash.slice(1))),`Missing native graph target: ${node.label}`);
}
// Compare headings after the same text-accent conversion used by the manuscript renderer.
const renderedTitles=JSON.parse(execFileSync('python3',['-c',`
import json,sys
sys.path.insert(0,'scripts')
from generate_verso_blueprint import plain_latex
blocks=json.load(open('formalization/status.json'))['blocks']
print(json.dumps({b['id']:plain_latex(b['title']) for b in blocks}))
`],{cwd:path.resolve(website,'..'),encoding:'utf8'}));
for(const block of project.blocks){
  const file=`blueprint/chapter-${block.section.toLowerCase()}/index.html`;
  const heading=blockHeadings.get(file)?.get('paper-'+block.id.replaceAll('.','-'));
  assert(heading,`Missing paper block: ${block.id}`);
  assert(heading.includes(renderedTitles[block.id]),`Wrong heading: ${block.id}`);
  assert(heading.includes(block.type),`Wrong block type: ${block.id}`);
  if(block.type!=='Example')assert(heading.includes(block.id));
  checkPaperDestination(block.page,block.destination,block.id);
  const paperLink=blockPaperLinks.get(file)?.get('paper-'+block.id.replaceAll('.','-'));
  assert(paperLink,`Missing manuscript link: ${block.id}`);
  const paperURL=new URL(paperLink,site+base+file);
  assert.equal(localFile(paperURL),manuscript);
  assert.equal(paperURL.hash,`#page=${block.page}`,`Wrong Blueprint manuscript link: ${block.id}`);
}
const coverage=interactive('coverage.html'),cd=coverage.window.document;
const topicRows=[...cd.querySelectorAll('[data-topic][data-kind="topic"]')];
const referenceRows=[...cd.querySelectorAll('[data-topic][data-kind="reference"]')];
const topicData=JSON.parse(fs.readFileSync(path.join(website,'_data/coverage.json'),'utf8'));
assert(Array.isArray(topicData.references)&&topicData.references.length,
  'Coverage includes the manuscript reference inventory.');
assert.equal(referenceRows.length,topicData.references.length,'Every reference has one coverage entry.');
assert.equal(new Set(referenceRows.map(row=>row.id)).size,referenceRows.length);
const referenceById=new Map(topicData.references.map(reference=>[reference.id,reference]));
for(const row of referenceRows){
  const reference=referenceById.get(row.id);
  assert(reference,`Unknown reference row: ${row.id}`);
  assert.equal(row.dataset.status,'reference');
  assert.equal(row.dataset.types,'Reference');
  assert.equal(row.dataset.importance,'','References are not assigned mechanics-topic importance.');
  assert.equal(row.dataset.lean,'','Citing a work is not a claim that it is Lean-formalized.');
  assert(!row.querySelector('.coverage-checked,.coverage-missing'),'References do not inherit result/proof coverage badges.');
  for(const field of ['title','citation','contribution','use','passage'])
    assert(row.textContent.includes(reference[field]),`Reference ${reference.key} omits ${field}.`);
  const hrefs=[...row.querySelectorAll('a[href]')].map(link=>new URL(link.getAttribute('href'),site+base).href);
  assert(hrefs.includes(new URL(reference.bibliography.url,site+base).href),`Missing bibliography link: ${reference.key}`);
  for(const page of reference.citedPages)
    assert(hrefs.includes(new URL(`output/pdf/aocm.pdf#page=${page}`,site+base).href),`Missing citing-page link: ${reference.key}, ${page}`);
  for(const link of reference.links)assert(hrefs.includes(new URL(link.url).href),`Missing source link: ${reference.key}`);
  for(const link of row.querySelectorAll('a[href*=".pdf#page="]'))
    assert(new URL(link.getAttribute('href'),site+base).pathname===base+'output/pdf/aocm.pdf',
      'All reference paper links point to the complete manuscript.');
  assert(!row.querySelector('a[href*="research/"],a[href*="companion"],a[href*="journal"]'),
    'Internal reference-review materials are not website links.');
  for(const field of ['review','judgment','checkedSources','reviewDate'])
    assert(!Object.hasOwn(reference,field),`Internal review field must not be exported: ${field}`);
}

for(const topic of topicData.items)for(const location of topic.locations){
  assert(/^output\/pdf\/aocm\.pdf#page=[1-9]\d*$/.test(location.url));
  const page=Number(location.url.split('#page=')[1]);
  if(location.anchor)checkPaperDestination(page,location.anchor,`${topic.id}: ${location.label}`);
  else assert.equal(location.blockType,'Remark','Only unnumbered remarks lack a named PDF destination.');
}
const contentHash=file=>createHash('sha256').update(fs.readFileSync(path.join(website,file))).digest('hex');
const coverageScriptHash=contentHash('dist/assets/coverage.js');
const projectStyleHash=contentHash('dist/assets/project.css');
const coveragePageHash=createHash('sha256').update([
  contentHash('_data/coverage.json'),coverageScriptHash,projectStyleHash,
  contentHash('coverage.html'),contentHash('_layouts/default.html'),
].join(':')).digest('hex');
const coverageScriptURL=new URL(cd.querySelector('script[src*="/assets/coverage.js"]').src);
assert.equal(coverageScriptURL.searchParams.get('v'),coverageScriptHash,
  'The coverage script URL is versioned by its actual content.');
const coverageNavigation=cd.querySelector('nav a[href*="/coverage.html"]');
assert.equal(new URL(coverageNavigation.href).searchParams.get('v'),coveragePageHash,
  'The coverage page URL versions its embedded data, template, style and script.');
assert.equal(topicRows.length,topicData.items.length);
const form=cd.getElementById('coverage-controls');
const facets=['category','importance','paper','lean'];
const options=name=>[...form.querySelectorAll(`input[type="checkbox"][name="${name}"]`)];
const selected=name=>options(name).filter(input=>input.checked).map(input=>input.value);
const excluded=name=>options(name).filter(input=>input.indeterminate).map(input=>input.value);
const allItems=[...topicData.items,...topicData.references.map(reference=>({...reference,
  paperStatus:'reference',blockTypes:['Reference'],leanStatus:'',importance:''}))];
const visible=()=>[...cd.querySelectorAll('[data-topic]')].filter(row=>!row.hidden);
const ids=items=>items.map(item=>item.id).sort();
const search=cd.querySelector('input#coverage-search[name="q"]');
assert(search,'Coverage search is a named text control.');
assert.deepEqual([...cd.querySelectorAll('#coverage-sort option')].map(option=>option.value),
  ['relevance','importance','name','name-desc']);
assert.equal(cd.getElementById('coverage-sort').value,'relevance');
for(const [facet,label] of [['paper','Type'],['lean','Lean']]){
  const panel=cd.querySelector(`[data-facet="${facet}"]`);
  assert.equal(panel.querySelector('summary').childNodes[0].textContent.trim(),label);
  assert.equal(panel.querySelector('legend').textContent.trim(),label,
    'Visible and accessible facet names must agree.');
}
const referenceOption=options('paper').find(input=>input.value==='Reference');
assert(referenceOption,'Reference is a Type option.');
assert.deepEqual(selected('paper'),[],'No Type is positively selected by default.');
assert.deepEqual(excluded('paper'),['Reference'],'Reference is explicitly excluded, not unrestricted.');
assert.equal(referenceOption.dataset.state,'excluded');
assert(!referenceOption.checked&&referenceOption.indeterminate);
assert(referenceRows.every(row=>row.hidden),'No reference rows are displayed by default.');
assert(cd.querySelector('#coverage-active button[data-value="Reference"]')?.textContent.includes('Exclude Reference'),
  'The default exclusion is visible as an exclusion chip.');
const initialTitles=new Map(topicRows.map(row=>[row.id,row.querySelector('.coverage-topic > summary').textContent]));
const byImportance=(a,b)=>b.importance-a.importance||a.title.localeCompare(b.title);
const expectedImportance=items=>[...items].sort(byImportance).map(item=>item.id);
const visibleSnippets=()=>[...cd.querySelectorAll('.coverage-match')].filter(element=>
  !element.hidden&&element.textContent.trim());
assert.deepEqual(visible().map(row=>row.id),expectedImportance(topicData.items),
  'Without a positive search term, relevance falls back to importance and topic name.');
for(const name of facets){
  assert(options(name).length,`Missing checkbox facet: ${name}`);
  const panel=cd.querySelector(`details.coverage-facet[data-facet="${name}"]`);
  assert(panel?.querySelector('[data-selected-count]'),`Missing facet selection count: ${name}`);
  for(const input of options(name))assert(input.closest('label')?.querySelector('[data-option-count]'));
}
function pick(name,values){
  assert(values.every(value=>options(name).some(input=>input.value===value)),`Unknown ${name} option`);
  for(const input of options(name)){
    input.checked=values.includes(input.value);
    if(name==='paper'){
      input.indeterminate=false;
      input.dataset.state=input.checked?'included':'neutral';
    }
  }
  if(name==='paper'&&!values.length){
    const reference=options(name).find(input=>input.value==='Reference');
    reference.checked=false;reference.indeterminate=true;reference.dataset.state='excluded';
  }
  options(name)[0].dispatchEvent(new coverage.window.Event('change',{bubbles:true}));
}
function query(value){
  search.value=value;search.dispatchEvent(new coverage.window.Event('input',{bubbles:true}));
}
function sortBy(value){
  const input=cd.getElementById('coverage-sort');input.value=value;
  input.dispatchEvent(new coverage.window.Event('change',{bubbles:true}));
}
async function resetCoverage(){
  form.reset();await new Promise(resolve=>coverage.window.setTimeout(resolve,5));
}
function navigate(queryString){
  coverage.window.history.pushState({test:true},'',`coverage.html${queryString}`);
  coverage.window.dispatchEvent(new coverage.window.PopStateEvent('popstate'));
}
function matchesFacet(item,name,value){
  if(name==='paper')return item.paperStatus===value||item.blockTypes.includes(value);
  if(name==='category')return (item.categories||[item.category]).includes(value);
  return String(name==='lean'?item.leanStatus:item[name])===value;
}
function assertFacetCounts(){
  // Use the source inventory rather than the script's search index or hidden rows.
  // These checks run with an empty query, so only independent facet semantics apply.
  assert.equal(search.value,'');
  for(const name of facets){
    const candidates=allItems.filter(item=>facets.filter(other=>other!==name).every(other=>
      (!selected(other).length||selected(other).some(value=>matchesFacet(item,other,value)))&&
      !excluded(other).some(value=>matchesFacet(item,other,value))));
    const badge=cd.querySelector(`[data-facet="${name}"] [data-selected-count]`);
    const includedCount=selected(name).length,excludedCount=excluded(name).length;
    const badgeParts=excludedCount?[...(includedCount?[`+${includedCount}`]:[]),`−${excludedCount}`]:
      includedCount?[String(includedCount)]:[];
    assert.equal(badge.textContent.trim(),badgeParts.length?`(${badgeParts.join(', ')})`:'');
    for(const input of options(name)){
      const count=candidates.filter(item=>matchesFacet(item,name,input.value)).length;
      assert.equal(input.closest('label').querySelector('[data-option-count]').textContent.trim(),String(count),
        `Wrong count for ${name}=${input.value}; omit the option's own facet from the count.`);
      assert.equal(input.disabled,count===0&&!input.checked&&!input.indeterminate,
        `Only unselected empty options should be disabled: ${name}=${input.value}`);
    }
  }
}
assertFacetCounts();
for(const status of ['body','Context','missing',...topicData.blockTypes.filter(type=>type!=='Reference')]){
  pick('paper',[status]);
  assert(visible().length>0,`No topics for paper filter: ${status}`);
  assert.deepEqual(ids(visible()),ids(topicData.items.filter(item=>matchesFacet(item,'paper',status))));
}
pick('paper',[]);
// A facet is a union; distinct facets intersect. Counts must not erase alternatives.
pick('paper',['Theorem','Definition']);
pick('category',['foundations','energy']);
pick('importance',['3','2']);
pick('lean',['checked','none']);
const combined=topicData.items.filter(item=>
  ['Theorem','Definition'].some(type=>item.blockTypes.includes(type))&&
  ['foundations','energy'].includes(item.category)&&[3,2].includes(item.importance)&&
  ['checked','none'].includes(item.leanStatus));
assert(combined.length>0);
assert.deepEqual(ids(visible()),ids(combined),'Use OR within each facet and AND between facets.');
assertFacetCounts();
assert.deepEqual(new URL(coverage.window.location.href).searchParams.getAll('paper').sort(),['Definition','Theorem']);
assert.equal(cd.querySelectorAll('#coverage-active button').length,8);
const categoryChip=cd.querySelector('#coverage-active button[data-filter="category"][data-value="foundations"]');
assert(categoryChip?.getAttribute('aria-label')?.includes('Remove'),'Filter chips need a useful accessible name.');
categoryChip.click();
assert.deepEqual(selected('category'),['energy']);
assert(visible().every(row=>row.dataset.category==='energy'));
assert.equal(cd.querySelectorAll('#coverage-active button').length,7);
assertFacetCounts();
await resetCoverage();
assert.equal(visible().length,topicRows.length);
assert.equal(cd.querySelectorAll('#coverage-active button').length,1,'Reset restores the explicit Reference exclusion chip.');
assert.equal(coverage.window.location.search,'');
// Clicking a chip after typing blurs search before the chip's click fires.
pick('importance',['3','2']);
pick('lean',['checked']);
search.focus();
query('Newton');
const pressedChip=cd.querySelector('#coverage-active button[data-filter="importance"][data-value="3"]');
assert(pressedChip);
pressedChip.dispatchEvent(new coverage.window.MouseEvent('mousedown',{bubbles:true}));
search.blur();
search.dispatchEvent(new coverage.window.Event('change',{bubbles:true}));
assert(pressedChip.isConnected,'Search blur must not detach the chip awaiting a click.');
pressedChip.click();
assert.deepEqual(selected('importance'),['2'],'The pressed chip removes its own option.');
assert.deepEqual(selected('lean'),['checked'],'Removing a chip preserves other facets.');
assert.equal(search.value,'Newton','Removing a chip preserves the search query.');
const afterChip=new URL(coverage.window.location.href);
assert.deepEqual(afterChip.searchParams.getAll('importance'),['2']);
assert.deepEqual(afterChip.searchParams.getAll('lean'),['checked']);
assert.equal(afterChip.searchParams.get('q'),'Newton');
await resetCoverage();
// Relevance must follow the current query, rather than the last selected sort option.
query('Newton’s second law');
assert.equal(visible()[0]?.id,'newton-02','The exact law precedes incidental Newton references.');
assert(!new URL(coverage.window.location.href).searchParams.has('sort'),'Default relevance is omitted from shared URLs.');
const newtonRow=cd.getElementById('newton-02');
const newtonDetails=newtonRow.querySelector('.coverage-topic');
const newtonSummary=newtonDetails.querySelector('summary');
const newtonLink=newtonDetails.querySelector('a[href]');
const newtonHref=newtonLink.getAttribute('href');
assert([...newtonSummary.querySelectorAll('mark')].some(mark=>mark.textContent==="Newton's"),
  'Curly-apostrophe input highlights the original straight-apostrophe title.');
newtonDetails.open=true;
query('KAM theorem');
assert.equal(visible()[0]?.id,'nonlinear-06','Editing a query recomputes relevance immediately.');
query('Newton’s second law');
assert.equal(visible()[0]?.id,'newton-02');
assert.equal(newtonRow.querySelector('.coverage-topic'),newtonDetails,'Highlighting retains the details element.');
assert(newtonDetails.open,'Editing a query preserves an opened topic.');
assert(newtonLink.isConnected,'Highlighting must not replace the linked evidence node.');
assert.equal(newtonLink.getAttribute('href'),newtonHref,'Evidence links keep their original destinations.');
query('"Newton\'s second law" Newton');
assert.equal(newtonSummary.querySelectorAll('mark').length,1,'Overlapping title matches form one highlight.');
assert(!newtonRow.querySelector('mark mark'),'Highlights must never become nested.');
query('"Newton\'s second law" Newton');
assert.equal(newtonSummary.querySelectorAll('mark').length,1,'Repeated updates do not accumulate highlights.');
assert.equal(newtonSummary.textContent,initialTitles.get('newton-02'),'Highlighting preserves original title text.');
newtonDetails.open=false;
query('Euler–Lagrange');
const eulerLagrangeOrder=visible().map(row=>row.id);
assert(eulerLagrangeOrder.includes('lagrangian-03'),'The Euler–Lagrange topic is searchable.');
for(const dash of ['-','‐','‑','‒','—','―','−','﹣','－']){
  query('Euler'+dash+'Lagrange');
  assert.deepEqual(visible().map(row=>row.id),eulerLagrangeOrder,
    'Dash variant '+dash+' must preserve search results and relevance order.');
}
query('"Euler-Lagrange equations"');
const eulerSummary=cd.querySelector('#lagrangian-03 .coverage-topic > summary');
assert.equal(eulerSummary.querySelector('mark')?.textContent,'Euler–Lagrange equations',
  'An ASCII-hyphen phrase highlights the original en-dash spelling.');
assert.equal(eulerSummary.textContent,initialTitles.get('lagrangian-03'),
  'Dash normalization must not change displayed text.');
query('"Euler-Poincare-Lie-Poisson correspondence"');
assert(visible().some(row=>row.id==='correspondence-07'));
assert.equal(cd.querySelector('#correspondence-07 .coverage-topic > summary mark')?.textContent,
  'Euler–Poincaré–Lie–Poisson correspondence',
  'Multiple dash variants and accent folding retain the original highlight range.');
query('-"Euler–Lagrange equations"');
const excludedEulerOrder=visible().map(row=>row.id);
assert(!excludedEulerOrder.includes('lagrangian-03'));
query('-"Euler-Lagrange equations"');
assert.deepEqual(visible().map(row=>row.id),excludedEulerOrder,
  'Dash normalization also applies within excluded phrases.');
assert.equal(cd.querySelectorAll('.coverage-table mark').length,0,
  'Excluded phrases do not create positive highlights.');
query('barycenter');
assert.equal(visible()[0]?.id,'particles-04','An exact alias identifies its topic.');
const centerRow=cd.getElementById('particles-04');
assert(centerRow.querySelector('.coverage-detail').textContent.includes('barycenter'),'Searchable aliases are also readable.');
const aliasSnippet=centerRow.querySelector('.coverage-match');
assert(aliasSnippet&&!aliasSnippet.hidden&&aliasSnippet.querySelector('mark')?.textContent==='barycenter',
  'An alias-only match has a visible highlighted explanation.');
assert(!aliasSnippet.closest('details'),'The match explanation is visible without expanding details.');
query('Lagrange d Alembert equations');
assert(visible().some(row=>row.id==='lagrangian-25'),'Separated d’Alembert search terms still find the forced equations.');
const letterMarks=visible().flatMap(row=>[...row.querySelectorAll('mark')])
  .filter(mark=>mark.textContent.toLowerCase()==='d');
assert(letterMarks.length,'The standalone d in d’Alembert remains highlighted.');
for(const mark of letterMarks){
  assert(!/[\p{L}\p{N}_]$/u.test(mark.previousSibling?.textContent??'')&&
    !/^[\p{L}\p{N}_]/u.test(mark.nextSibling?.textContent??''),
    'A single-letter query must not highlight the interior of an unrelated word.');
}
assert([...cd.querySelectorAll('[data-search-field="reference"]')].every(element=>!element.textContent.includes('--')),
  'Displayed manuscript source titles convert TeX prose dashes.');
assert(visibleSnippets().every(element=>!element.textContent.includes('--')),
  'Match explanations display prose dashes rather than TeX source notation.');
query('q');
assert([...cd.querySelectorAll('#foundations-08 [data-search-field="alias"] mark')]
  .some(mark=>mark.textContent==='q'),'A single-letter state coordinate remains searchable and highlighted.');
query('Γ');
assert([...cd.querySelectorAll('#foundations-31 [data-search-field="scope"] mark')]
  .some(mark=>mark.textContent==='Γ'),'A single mathematical symbol remains searchable and highlighted.');
query('POINCARE');
assert(visible()[0].dataset.title.startsWith('Poincaré'),
  'A topic name beginning with the query precedes a name containing it later.');
assert.equal(cd.querySelector('#statistical-03 .coverage-topic > summary mark')?.textContent,'Poincaré',
  'Case/accent-insensitive matching highlights the original accented text.');
query('Poincare\u0301');
assert.equal(cd.querySelector('#statistical-03 .coverage-topic > summary mark')?.textContent,'Poincaré',
  'A decomposed accented query matches the same original text.');
query('Poincare -recurrence');
assert(visible().every(row=>[...row.querySelectorAll('mark')].every(mark=>
  !mark.textContent.toLowerCase().includes('recurrence'))),'Excluded terms are not highlighted.');
query('-recurrence');
assert.equal(cd.querySelectorAll('.coverage-table mark').length,0,'Exclusion-only searches have no positive highlights.');
assert.deepEqual(visible().map(row=>row.id),expectedImportance(topicData.items.filter(item=>visible().some(row=>row.id===item.id))),
  'Exclusion-only relevance uses the ordinary importance ordering.');
query('"motion radial"');
assert(!visible().some(row=>row.id==='celestial-01'),'A quoted phrase cannot cross from a topic title into an alias.');
// Select an actual substring pair from the current inventory, independent of
// chapter numbering. The longer-number topic must have no separate occurrence
// of the shorter number in any searchable field or displayed location label.
const numberedLocations=topicData.items.flatMap(item=>item.locations
  .filter(location=>/^\d+\.\d+$/.test(location.blockId))
  .map(location=>({topic:item.id,number:location.blockId})));
const paperNumbers=[...new Set(numberedLocations.map(location=>location.number))];
const numberTokens=row=>[...row.querySelectorAll('[data-search-field],.coverage-locations a')]
  .flatMap(element=>element.textContent.match(/[\p{L}\p{N}_.]+/gu)??[]);
const numberPair=numberedLocations.flatMap(long=>paperNumbers
  .filter(short=>long.number!==short&&long.number.endsWith(short)
    &&!numberTokens(cd.getElementById(long.topic)).includes(short))
  .map(short=>({...long,short})))[0];
assert(numberPair,'The inventory supplies a numeric substring regression case.');
query(numberPair.short);
assert(visible().length>0,'An actual numbered block remains searchable.');
assert(!visible().some(row=>row.id===numberPair.topic),
  `Block ${numberPair.short} must not match block ${numberPair.number}.`);
query(numberPair.number);
assert(visible().some(row=>row.id===numberPair.topic),'The longer block number remains searchable in its own right.');
const contextLabel=topicData.items.find(item=>item.id==='celestial-01').locations[0].label;
query(`"${contextLabel}"`);
assert(visible().some(row=>row.id==='celestial-01'),'Visible paper-location labels are searchable as quoted phrases.');
const contextLink=[...cd.querySelectorAll('#celestial-01 .coverage-locations a')]
  .find(link=>link.textContent===contextLabel);
assert.equal(contextLink?.querySelector('mark')?.textContent,contextLabel,
  'A matching visible paper label receives its own highlight.');
sortBy('name');
query('Newton');
assert.deepEqual(visible().map(row=>row.dataset.title),visible().map(row=>row.dataset.title).sort((a,b)=>a.localeCompare(b)),
  'An explicitly selected alphabetical order survives a search edit.');
sortBy('importance');
query('Newton’s second law');
assert.deepEqual(visible().map(row=>row.id),expectedImportance(topicData.items.filter(item=>visible().some(row=>row.id===item.id))),
  'Explicit importance ordering is honored even when relevance would differ.');
assert.equal(new URL(coverage.window.location.href).searchParams.get('sort'),'importance');
sortBy('relevance');
assert.equal(visible()[0]?.id,'newton-02');
query('');
assert.equal(cd.querySelectorAll('.coverage-table mark').length,0,'Clearing search removes old highlights.');
assert.equal(visibleSnippets().length,0,'Clearing search removes visible match explanations.');
assert.deepEqual(visible().map(row=>row.id),expectedImportance(topicData.items));
for(const row of topicRows)assert.equal(row.querySelector('.coverage-topic > summary').textContent,initialTitles.get(row.id));
query('barycenter');
await resetCoverage();
assert.equal(cd.getElementById('coverage-sort').value,'relevance');
assert.equal(cd.querySelectorAll('.coverage-table mark').length,0,'Reset removes highlights.');
assert.equal(visibleSnippets().length,0,'Reset removes match explanations.');
for(const term of ['KAM','Ostrogradsky','Newton','Poincare','3.3']){
  query(term);assert(visible().length>0,`Coverage search failed: ${term}`);
}
query('Poincare');const unaccented=ids(visible());
query('Poincaré');assert.deepEqual(ids(visible()),unaccented,'Search ignores accents.');
query('"smooth geometry"');
assert(visible().some(row=>row.id==='foundations-11'),'Search includes the scope text.');
const scopeSnippet=cd.querySelector('#foundations-11 .coverage-match');
assert(scopeSnippet&&!scopeSnippet.hidden&&scopeSnippet.querySelector('mark')?.textContent==='smooth geometry',
  'A detail-only match explains itself outside the collapsed topic.');
assert(!scopeSnippet.closest('details'));
query('"Foundations & model commitments"');
assert(visible().some(row=>row.id==='foundations-11'),'Search includes category titles.');
query('AOCM.EvolutionModel.existsUnique_maximal_motion');
assert(visible().some(row=>row.id==='foundations-11'),'Search includes mapped declaration names.');
query('AOCM.CartChainBenchmark.Parameters.rodForce_eq_tension');
assert(visible().some(row=>row.id==='computation-12'),'Search includes library-only declaration names.');
query('Poincare recurrence');
assert(visible().some(row=>row.id==='statistical-03'),'Separate search words can occur in a topic.');
query('"recurrence Poincare"');
assert(!visible().some(row=>row.id==='statistical-03'),'Quoted phrases require contiguous words in order.');
query('Poincare -recurrence');
assert(visible().length>0&&!visible().some(row=>row.id==='statistical-03'),'Excluded words remove matching topics.');
query('Poincare -"recurrence theorem"');
assert(visible().length>0&&!visible().some(row=>row.id==='statistical-03'),'Excluded quoted phrases are supported.');
query('"end-to-end"');
assert(visible().some(row=>row.id==='computation-12'),'Internal hyphens remain part of the term.');
query('');
for(const item of topicData.items){
  const row=cd.getElementById(item.id);
  const mapped=item.locations.filter(l=>l.declarations.length);
  assert.equal(row.querySelectorAll('.coverage-declarations a').length,
    mapped.reduce((n,l)=>n+l.declarations.length,0)+item.libraryDeclarations.length);
  for(const location of mapped){
    const block=project.blocks.find(b=>b.id===location.blockId);
    assert(block,`Unknown paper mapping: ${item.id}`);
    assert.deepEqual(location.declarations.map(d=>d.name),block.declarations.map(d=>d.name));
  }
  for(const declaration of item.libraryDeclarations){
    assert(api.declarations.some(d=>d.name===declaration.name&&d.href===declaration.url));
  }
  if(!item.libraryDeclarations.length&&item.locations.length&&item.locations.every(l=>['Context','Remark'].includes(l.blockType)))
    assert.equal(item.leanStatus,'none','Prose must not inherit the adjacent theorem’s proof status.');
  if(!item.locations.length)assert.equal(item.leanStatus,item.libraryDeclarations.length?'library':'pending');
}
pick('lean',['library']);
assert(visible().every(row=>row.dataset.lean==='library'));
assert(visible().some(row=>row.id==='lagrangian-16'),'The general Rayleigh API remains discoverable as library coverage.');
assert.equal(topicData.items.find(item=>item.id==='lagrangian-16').paperStatus,'missing',
  'The Rayleigh API is library-only after removal of the manuscript library survey.');
assert.equal(topicData.items.find(item=>item.id==='lagrangian-16').locations.length,0,
  'Library-only coverage must not retain a link to the removed paper discussion.');
{
  const gauss=topicData.items.find(item=>item.id==='constraints-15');
  assert.equal(gauss.paperStatus,'context','Gauss’s principle is historical context, not a proved minimization theorem.');
  assert.equal(gauss.leanStatus,'none');
  assert(gauss.locations.length>0&&gauss.locations.every(location=>location.blockType==='Context'));
}
pick('lean',['checked']);
for(const id of ['computation-13','correspondence-04']) {
  assert(visible().some(row=>row.id===id),`The constructed rod-forest results must be discoverable: ${id}`);
  assert.equal(topicData.items.find(item=>item.id===id).paperStatus,'body',
    'The worked family supplies formal manuscript evidence for construction and forced correspondence.');
}
for(const [id,labels] of [
  ['computation-12',['prop:forest-regularity','prop:forest-initial','prop:forest-reactions','prop:forest-energy','prop:forest-rest','prop:cart-energy']],
  ['constraints-21',['prop:forest-energy']],
  ['constraints-23',['prop:forest-regularity']],
  ['statics-09',['prop:forest-rest']],
]) {
  const item=topicData.items.find(topic=>topic.id===id);
  assert(visible().some(row=>row.id===id),`Checked worked-example results must be discoverable: ${id}`);
  assert.equal(item.paperStatus,'body',`The worked section supplies formal manuscript evidence: ${id}`);
  assert.equal(item.leanStatus,'checked',`All formal paper locations must have checked Lean correspondence: ${id}`);
  for(const label of labels) {
    const block=project.blocks.find(entry=>entry.labels.includes(label));
    assert(block,`Missing worked-example source label: ${label}`);
    const location=item.locations.find(entry=>entry.blockId===block.id);
    assert(location,`Missing worked-example block ${block.id} for ${id}`);
    assert(['Proposition','Theorem','Corollary'].includes(block.type),
      `The linked application block must state a result: ${block.id}`);
    assert.equal(location.blockType,block.type);
    assert(location.declarations.length>0,`No Lean correspondence for ${id}: ${block.id}`);
    assert.equal(block.status,'proved',`The linked result must be proved: ${block.id}`);
    assert(block.declarations.every(declaration=>declaration.trust==='checked'));
  }
}
{
  const block=project.blocks.find(entry=>entry.labels.includes('thm:forest-forced-correspondence'));
  assert(block,'Missing the general forced-correspondence theorem.');
  const item=topicData.items.find(topic=>topic.id==='correspondence-04');
  const location=item.locations.find(entry=>entry.blockId===block.id);
  assert(location,`Missing forced-correspondence block ${block.id}`);
  assert.equal(location.blockType,'Theorem');
  assert.equal(block.status,'proved');
  assert(location.declarations.length>0);
  assert(block.declarations.every(declaration=>declaration.trust==='checked'));
}
pick('lean',[]);
query('regularity');
pick('category',['foundations']);
pick('importance',['3']);
pick('paper',['Theorem']);
pick('lean',['checked']);
assert(visible().some(row=>row.id==='foundations-11'),'Combined filters retain the local-determinism entry.');
assert(visible().every(row=>row.dataset.category==='foundations'&&row.dataset.importance==='3'&&row.dataset.lean==='checked'&&row.dataset.types.includes('Theorem')));
// A stale/shared URL may select an empty combination even though the UI disables it.
navigate('?category=foundations&paper=Theorem&lean=pending');
assert.equal(visible().length,0,'Contradictory filters show an empty state.');
assert(!cd.getElementById('coverage-empty').hidden);
assert(cd.querySelector('.coverage-table').hidden);
assertFacetCounts();
assert(options('paper').find(input=>input.value==='Theorem').checked);
assert(!options('paper').find(input=>input.value==='Theorem').disabled,'A selected empty option stays removable.');
await resetCoverage();
assert.equal(visible().length,topicRows.length,'Reset restores all topics.');
assert.equal(coverage.window.location.search,'');
for(const order of ['relevance','name','name-desc','importance']){
  sortBy(order);
  const expected=[...topicData.items].sort((a,b)=>
    (['relevance','importance'].includes(order)?b.importance-a.importance:0)||
    (order==='name-desc'?b.title.localeCompare(a.title):a.title.localeCompare(b.title)));
  assert.deepEqual(visible().map(row=>row.id),expected.map(item=>item.id),`Wrong ${order} ordering.`);
}
navigate('?q=Newton&sort=importance&keep=1#newton-02');
assert.equal(cd.getElementById('coverage-sort').value,'importance','Legacy explicit importance sorting restores from a URL.');
assert.equal(new URL(coverage.window.location.href).searchParams.get('sort'),'importance');
assert.deepEqual(visible().map(row=>row.id),expectedImportance(topicData.items.filter(item=>visible().some(row=>row.id===item.id))));
navigate('?q=Newton%E2%80%99s%20second%20law&sort=relevance&keep=1#newton-02');
assert.equal(visible()[0]?.id,'newton-02','Navigation recomputes relevance for the restored query.');
assert(!new URL(coverage.window.location.href).searchParams.has('sort'),'Explicit default relevance normalizes away.');
assert.equal(new URL(coverage.window.location.href).searchParams.get('keep'),'1');
assert.equal(coverage.window.location.hash,'#newton-02');
navigate('?q=KAM&lean=pending#foundations-11');
assert(visible().length>0&&visible().every(row=>row.dataset.lean==='pending'),'Legacy single-value URL filters restore on navigation.');
assert.equal(search.value,'KAM');
navigate('?paper=Theorem&paper=Definition&paper=Theorem&paper=all&paper=obsolete&lean=all&sort=obsolete&category=obsolete&keep=1#foundations-11');
assert.deepEqual(selected('paper').sort(),['Definition','Theorem']);
assert.deepEqual(ids(visible()),ids(topicData.items.filter(item=>item.blockTypes.some(type=>['Definition','Theorem'].includes(type)))));
const restored=new URL(coverage.window.location.href);
assert.deepEqual(restored.searchParams.getAll('paper').sort(),['Definition','Theorem']);
for(const key of ['lean','sort','category'])assert(!restored.searchParams.has(key),`Discard invalid/default ${key} values.`);
assert.equal(restored.searchParams.get('keep'),'1','Preserve unrelated URL parameters.');
assert.equal(restored.hash,'#foundations-11');
assert.equal(coverage.window.history.state.test,true,'Normalization preserves navigation state.');
assert(cd.querySelector('#foundations-11 details').open,'Topic permalinks open scope and declarations.');
navigate('?paper=all&category=all&importance=all&lean=all');
assert.equal(visible().length,allItems.length,'An explicit unrestricted Type includes topics and references.');
assert.equal(coverage.window.location.search,'?paper=all');
navigate('#%E0%A4%A'); // malformed fragments must not throw during decoding
const unsafe='<img src=x onerror="window.coverageInjected=1">';
query(unsafe);
assert.equal(coverage.window.coverageInjected,undefined);
assert(!cd.querySelector('#coverage-active img'),'Query text must never become HTML.');
assert(!cd.querySelector('.coverage-table img'),'Highlighting and match snippets must never parse search text as HTML.');
assert.equal(new URL(coverage.window.location.href).searchParams.get('q'),unsafe);
await resetCoverage();
// Opening a shared URL directly exercises initialization, not just popstate.
const startup=new JSDOM(read('coverage.html'),{
  runScripts:'outside-only',virtualConsole,
  url:site+base+`coverage.html?v=${coveragePageHash}&q=Newton&paper=Definition&paper=Definition&paper=obsolete&lean=all&sort=obsolete&keep=2`
});
try{
  startup.window.eval(`(()=>{${read('assets/coverage.js')}\n})()`);
  const initial=new URL(startup.window.location.href);
  assert.deepEqual(initial.searchParams.getAll('paper'),['Definition']);
  assert.equal(initial.searchParams.get('q'),'Newton');
  assert.equal(initial.searchParams.get('keep'),'2');
  assert.equal(initial.searchParams.get('v'),coveragePageHash,'Filtering preserves the page content version.');
  assert(!initial.searchParams.has('lean')&&!initial.searchParams.has('sort'));
  const initialRows=[...startup.window.document.querySelectorAll('[data-topic]')].filter(row=>!row.hidden);
  assert(initialRows.length>0&&initialRows.every(row=>row.dataset.types.split('|').includes('Definition')));
}finally{startup.window.close();}

// References share search and Type filtering, but never acquire topic importance
// or Lean proof status merely because the paper cites them.
await resetCoverage();
async function activateType(input){
  input.click();
  await new Promise(resolve=>coverage.window.setTimeout(resolve,0));
}
await activateType(referenceOption); // excluded -> unrestricted
assert.equal(referenceOption.dataset.state,'neutral');
assert(!referenceOption.checked&&!referenceOption.indeterminate);
assert.equal(visible().length,allItems.length);
assert.equal(new URL(coverage.window.location.href).searchParams.get('paper'),'all');
assert(!cd.querySelector('#coverage-active button[data-value="Reference"]'));
await activateType(referenceOption); // unrestricted -> included
assert.equal(referenceOption.dataset.state,'included');
assert(referenceOption.checked&&!referenceOption.indeterminate);
assert.deepEqual(ids(visible()),ids(topicData.references));
query('Holm');
search.dispatchEvent(new coverage.window.Event('change',{bubbles:true}));
assert.equal(referenceOption.dataset.state,'included');
assert(referenceOption.checked&&!referenceOption.indeterminate,
  'A checkbox-selected inclusion survives a subsequent search event.');
assert(visible().some(row=>row.id==='ref-holm2009geometric'));
assert(visible().every(row=>row.dataset.kind==='reference'));
assert.equal(new URL(coverage.window.location.href).searchParams.get('paper'),'Reference');
query('');
assert.deepEqual(ids(visible()),ids(topicData.references));
await activateType(referenceOption); // included -> excluded
assert.equal(referenceOption.dataset.state,'excluded');
assert(!referenceOption.checked&&referenceOption.indeterminate);
query('Holm');
search.dispatchEvent(new coverage.window.Event('change',{bubbles:true}));
assert.equal(referenceOption.dataset.state,'excluded');
assert(!referenceOption.checked&&referenceOption.indeterminate,
  'A checkbox-selected exclusion survives a subsequent search event.');
assert(visible().every(row=>row.dataset.kind==='topic'));
assert(!new URL(coverage.window.location.href).searchParams.has('paper'));
query('');
assert.deepEqual(ids(visible()),ids(topicData.items));
assert.equal(coverage.window.location.search,'','The lone default exclusion is omitted from URLs.');
cd.querySelector('#coverage-active button[data-value="Reference"]').click();
assert.equal(referenceOption.dataset.state,'neutral','Removing an exclusion chip makes that option unrestricted.');
assert.equal(visible().length,allItems.length);
assert.equal(new URL(coverage.window.location.href).searchParams.get('paper'),'all');
await resetCoverage();
assert.deepEqual(excluded('paper'),['Reference']);
assert.deepEqual(ids(visible()),ids(topicData.items));

navigate('?paper=Reference');
assert.deepEqual(ids(visible()),ids(topicData.references));
assert.deepEqual(selected('paper'),['Reference']);
assert.deepEqual(excluded('paper'),[]);
assertFacetCounts();
query('Marsden');
for(const key of ['marsden1999introduction','marsdenwest2001'])
  assert(visible().some(row=>row.id==='ref-'+key),`Author search finds ${key}.`);
assert(visible().some(row=>[...row.querySelectorAll('mark')].some(mark=>/marsden/i.test(mark.textContent))),
  'Reference-author matches are highlighted in their original spelling.');
query('Geometric Mechanics and Symmetry');
assert.equal(visible()[0]?.id,'ref-holm2009geometric','A reference-title match ranks before incidental mentions.');
query('Munoz-Diaz');const munozReferenceIds=ids(visible());
assert(munozReferenceIds.length,'An unaccented author query finds cited works.');
query('Muñoz–Díaz');
assert.deepEqual(ids(visible()),munozReferenceIds,'Reference search tolerates accent and dash variants.');
query('');
pick('category',['constraints']);
const constrainedReferences=topicData.references.filter(reference=>reference.categories.includes('constraints'));
assert(constrainedReferences.length);
assert.deepEqual(ids(visible()),ids(constrainedReferences),'Topic areas filter references by their stated subject areas.');
assertFacetCounts();
pick('category',[]);
pick('importance',['3']);
assert.equal(visible().length,0,'An importance filter does not invent ratings for references.');
pick('importance',[]);
pick('lean',['checked']);
assert.equal(visible().length,0,'A checked-Lean filter must not call a reference formalized.');
pick('lean',[]);
pick('paper',['Reference','Theorem']);
assert.deepEqual(ids(visible()),ids(allItems.filter(item=>matchesFacet(item,'paper','Reference')||matchesFacet(item,'paper','Theorem'))),
  'Reference can be included alongside another Type.');
navigate('?paper=body&paper=!Theorem');
assert.deepEqual(ids(visible()),ids(topicData.items.filter(item=>item.paperStatus==='body'&&!item.blockTypes.includes('Theorem'))),
  'An excluded Type vetoes a matching included group.');
assert.deepEqual(excluded('paper'),['Theorem']);
assertFacetCounts();
navigate('?paper=all');
assert.equal(visible().length,allItems.length);
assert.deepEqual(selected('paper'),[]);assert.deepEqual(excluded('paper'),[]);
navigate('?paper=!Reference');
assert.equal(visible().length,topicRows.length);
assert.equal(coverage.window.location.search,'');
navigate('?paper=Reference#ref-holm2009geometric');
assert(cd.querySelector('#ref-holm2009geometric details').open,'A reference permalink expands its information.');
assert(!cd.getElementById('ref-holm2009geometric').hidden);
navigate('?sort=area&keep=1');
assert.equal(cd.getElementById('coverage-sort').value,'relevance','Removed area sorting falls back to relevance.');
assert(!new URL(coverage.window.location.href).searchParams.has('sort'));
assert.equal(new URL(coverage.window.location.href).searchParams.get('keep'),'1');
assert.deepEqual(ids(visible()),ids(topicData.items));
navigate('?paper=obsolete');
assert.deepEqual(excluded('paper'),['Reference'],'Invalid Type states restore the default exclusion.');
assert.equal(coverage.window.location.search,'');
await resetCoverage();
assert(!files.some(file=>file.includes('companion')),'The companion must not be published, even at a direct URL.');
// Verify native doc-gen4 output and exercise its actual search implementation.
for(const [file,expected]of Object.entries(apiManifest.files))
  assert.equal(createHash('sha256').update(fs.readFileSync(path.join(dist,'documentation',file))).digest('hex'),expected,`doc-gen4 output changed: ${file}`);
const nativeIndex=JSON.parse(read('documentation/declarations/declaration-data.bmp'));
const searchContext={};
runInNewContext(read('documentation/declaration-data.js').replace(/^export /gm,'')+'\nthis.NativeDataCenter=DeclarationDataCenter;',searchContext);
const nativeSearch=new searchContext.NativeDataCenter(nativeIndex);
for(const term of ['ConfigurationManifold','existsUnique_maximal_motion','Hamiltonian']){
  assert(nativeSearch.search(term,false).length>0,`Native API search failed: ${term}`);
}
assert.equal(nativeSearch.search('not-a-declaration',false).length,0);
for(const info of Object.values(nativeIndex.declarations)){
  const url=new URL(info.docLink,site+base+'documentation/');
  const target=pages.get(localFile(url));
  assert(target?.has(decodeURIComponent(url.hash.slice(1))),`Native search anchor: ${info.docLink}`);
}
for(const d of api.declarations){
  const url=new URL(d.href,site+base);
  assert(pages.get(localFile(url))?.has(d.name),`Missing declaration: ${d.name}`);
}
const homeDom=new JSDOM(read('index.html'));
const home=homeDom.window.document;
assert.equal(home.querySelectorAll('nav a').length,5,'Homepage has five essential destinations.');
assert.equal(home.querySelectorAll('main p').length,1,'Homepage contains one short description.');
assert(home.querySelector('.page-header .project-name'),'Use Cayman’s standard header.');
assert(home.querySelector('.project-tagline a[rel="author"]'),'Keep the author linked.');
assert.deepEqual([...home.querySelectorAll('nav a')].map(a=>a.textContent.trim()),['Paper','Coverage','Blueprint','Documentation','GitHub']);
assert.equal(home.querySelector('nav a[href*="/coverage.html"]').getAttribute('href'),coverageNavigation.getAttribute('href'),
  'The homepage links to the same versioned coverage page.');
assert(read('assets/project.css').includes('linear-gradient(120deg, #1c3045, #39576c)'),'Use the project navy palette.');
assert(read('assets/css/style.css').includes('.page-header'),'Cayman stylesheet is present.');
assert(!files.some(f=>f.startsWith('_astro/')),'No Astro runtime or generated assets remain.');
assert.deepEqual(errors,[]);

assert.deepEqual(fs.readFileSync(path.join(dist,manuscript)),fs.readFileSync(path.join(website,'..',manuscript)),'Published manuscript differs from the checked PDF.');
console.log(`Website verified: ${files.length} permitted files; ${project.blocks.length} paper blocks; native Verso Blueprint and doc-gen4; ${topicRows.length} coverage topics; manuscript destinations, base-path links, and native search.`);
homeDom.window.close();
coverage.window.close();
