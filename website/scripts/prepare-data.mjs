import {readFileSync, writeFileSync, mkdirSync, cpSync, rmSync, existsSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {resolve, dirname, join} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {prepareApi} from './prepare-api.mjs';
import {prepareBlueprint} from './prepare-blueprint.mjs';
import {site,base,paperTitle,repository} from '../site.config.mjs';

const website=resolve(dirname(fileURLToPath(import.meta.url)), '..');
const root=resolve(website, '..');
const json=file=>JSON.parse(readFileSync(join(root,file),'utf8'));
const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
const proseDashes=text=>text.replace(/---/g,'—').replace(/--/g,'–');
const headingText=text=>{
  const value=proseDashes(text)
    .replace(/\\"([aouAOU])/g,(_,letter)=>(letter+'\u0308').normalize('NFC'))
    .replaceAll(String.raw`\(C^1\)`,'C¹');
  assert(!value.includes('\\'),`Unsupported TeX in a coverage heading: ${text}`);
  return value;
};
const status=json('formalization/status.json');
const audit=json('formalization/validation/last-run.json');
assert.equal(status.edition,'aocm.pdf','Use the complete manuscript for public paper links.');
// Paper correspondence is independent of the dependency-graph implementation.
const nodes=new Map();
for(const block of status.blocks)for(const declaration of block.declarations){
  if(!nodes.has(declaration.name))nodes.set(declaration.name,{...declaration,blocks:[]});
  nodes.get(declaration.name).blocks.push(block.id);
}
const correspondence={blocks:status.blocks,nodes:[...nodes.values()]};
assert.equal(audit.result,'pass','The recorded Lean audit must pass.');
assert.equal(audit.directAdmissions.length,0,'Revise the status wording if admissions are introduced.');
assert.equal(audit.admissionDependent.length,0,'Revise the status wording if admission dependencies are introduced.');
for(const [file,expected] of Object.entries(audit.sourceHashes))
  assert.equal(hash(join(root,'formalization',file)),expected,`Stale Lean audit: ${file}`);
// Validate the recorded replay against this snapshot; do not run Comparator here.
execFileSync('python3', [join(root, 'scripts/check_comparator.py'), '--check-record'],
  {cwd: root, stdio: 'inherit'});
for(const [file,expected] of Object.entries(status.paperHashes))
  assert.equal(hash(join(root,file)),expected,`Stale paper mapping: ${file}`);
for(const block of status.blocks){
  assert(['definition','proved'].includes(block.status));
  assert(block.declarations.length);
  for(const declaration of block.declarations) assert(existsSync(join(root,declaration.file)));
}
// Re-create only generated directories: no workspace-wide copying or deployment.
for(const name of ['public/output','public/data'])
  rmSync(join(website,name),{recursive:true,force:true});
const generated=join(website,'_data');
mkdirSync(generated,{recursive:true});
rmSync(join(generated,'project.json'),{force:true});
const abstract=proseDashes(readFileSync(join(root,'paper/sections/abstract.tex'),'utf8'))
  .replace(/\\(?:begin|end)\{abstract\}/g,'').replace(/~/g,' ').replace(/\s+/g,' ').trim();
assert(!abstract.includes('\\'),'Update the abstract conversion for new LaTeX commands.');
const manuscriptDate=readFileSync(join(root,'paper/sections/main.tex'),'utf8').match(/\\date\{Working manuscript --- ([^}]+)\}/)?.[1];
assert(manuscriptDate,'Missing manuscript revision date.');
// The repository and website share one preferred citation, dated by the paper.
const citationFile=JSON.parse(execFileSync('ruby',['-ryaml','-rjson','-e',
  'puts JSON.generate(YAML.load_file(ARGV.fetch(0)))',join(root,'CITATION.cff')],
  {encoding:'utf8'}));
const citation=citationFile['preferred-citation'];
assert.equal(citationFile['repository-code'],repository);
assert.equal(citationFile.url,site+base);
assert.equal(citation.type,'generic');
assert.equal(citation.status,'preprint');
assert.equal(citation.title,paperTitle.replaceAll('’', "'"));
assert.equal(citation.url,site+base+'paper.html','Cite the current manuscript, not an archived version.');
assert(/^\d{4}-\d{2}-\d{2}$/.test(citation.version),'Use an ISO manuscript revision date.');
assert.equal(new Intl.DateTimeFormat('en-GB',{
  day:'numeric',month:'long',year:'numeric',timeZone:'UTC',
}).format(new Date(citation.version+'T00:00:00Z')),manuscriptDate,'Update CITATION.cff for this manuscript revision.');
assert.equal(String(citation.year),citation.version.slice(0,4));
assert.equal(citation.notes,`Preprint, revision ${manuscriptDate}.`);
assert.deepEqual(citation.authors,citationFile.authors);
const authors=citation.authors.map(author=>{
  assert(author['family-names']&&author['given-names'],'Supply the manuscript author names.');
  return `${author['family-names']}, ${author['given-names']}`;
}).join(' and ');
const bibtex=`@misc{liu${citation.year}aocm,
  author = {${authors}},
  title = {${citation.title}},
  year = {${citation.year}},
  version = {${citation.version}},
  note = {${citation.notes}},
  url = {${citation.url}}
}`;
writeFileSync(join(generated,'paper.json'),JSON.stringify({title:paperTitle,date:manuscriptDate,abstract,bibtex},null,2)+'\n');
const manuscript='output/pdf/aocm.pdf';
mkdirSync(join(website,'public/output/pdf'),{recursive:true});
cpSync(join(root,manuscript),join(website,'public',manuscript));
const sourceRevision=execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim();
writeFileSync(join(website,'public/verification.json'),JSON.stringify({
  schemaVersion:1,sourceRepository:repository,sourceRevision,
  paperMap:`${repository}/blob/${sourceRevision}/formalization/paper-map.json`,
  lean:audit,axioms:json('formalization/validation/axioms.json'),
  architecture:json('formalization/validation/architecture.json'),
  comparator:json('formalization/validation/comparator.json'),
  paper:json('paper/validation.json')
},null,2)+'\n');
console.log(`Prepared ${status.blocks.length} paper blocks and the complete manuscript.`);

prepareApi(website,correspondence);
prepareBlueprint(website);

// Publish reviewed topic scope and manuscript locations, not internal research links.
const atlas=json('coverage/generated/topics.json');
for(const [file,expected] of Object.entries(atlas.manifest))
  assert.equal(hash(join(root,file)),expected,`Stale coverage inventory: ${file}`);
const levels=Object.fromEntries(atlas.importanceScale.levels.map(l=>[l.id,l.number]));
const blocksById=new Map(status.blocks.map(block=>[block.id,block]));
const api=json('website/reference/manifest.json');
const declarationsByName=new Map(api.declarations.map(declaration=>[declaration.name,declaration]));
const checkedLibraryNames=new Set(json('formalization/validation/axioms.json').declarations);
const categories=atlas.categories.map(({id,title})=>({id,title}));
const coverage={categories,blockTypes:atlas.blockTypes,items:atlas.items.map(item=>{
  const locations=item.locations.map(({code,label,blockType,title,url,anchor})=>{
    assert(/^output\/pdf\/aocm\.pdf#page=[1-9]\d*$/.test(url),`Use the complete manuscript: ${code}`);
    assert((typeof anchor==='string'&&anchor)||blockType==='Remark',`Missing PDF destination: ${code}`);
    const block=code.startsWith('m:')?blocksById.get(code.slice(2)):undefined;
    // Remarks are prose, not the adjacent theorem. Never inherit its proof status.
    if(block){
      assert.equal(block.type,blockType,`Mismatched coverage block: ${code}`);
      assert.equal(url,`output/pdf/aocm.pdf#page=${block.page}`,`Wrong manuscript page: ${code}`);
      assert.equal(anchor,block.destination,`Wrong manuscript destination: ${code}`);
    }
    return {label,blockType,title:headingText(title),url,anchor,blockId:block?.id,
      blueprint:block?`blueprint/chapter-${block.section.toLowerCase()}/#paper-${block.id.replaceAll('.','-')}`:null,
      declarations:block?block.declarations.map(d=>{
        const doc=declarationsByName.get(d.name);
        assert(doc,`Missing API target: ${d.name}`);
        assert.equal(d.trust,'checked',`Unchecked mapped declaration: ${d.name}`);
        return {name:d.name,url:doc.href};
      }):[]};
  });
  const formalLocations=locations.filter(l=>!['Context','Remark'].includes(l.blockType));
  const checked=locations.filter(l=>l.declarations.length);
  const libraryDeclarations=(item.leanDeclarations||[]).map(declaration=>{
    const doc=declarationsByName.get(declaration.name);
    assert(doc&&doc.module===declaration.module,`Incorrect library source: ${declaration.name}`);
    assert(checkedLibraryNames.has(declaration.name),`Unaudited library declaration: ${declaration.name}`);
    return {name:declaration.name,url:doc.href};
  });
  const leanStatus=checked.length?(checked.length===formalLocations.length?'checked':'partial'):
    (libraryDeclarations.length?'library':(!locations.length||formalLocations.length?'pending':'none'));
  const categoryTitle=categories.find(c=>c.id===item.category).title;
  const searchText=[item.title,...item.aliases,item.qualification,categoryTitle,
    ...locations.flatMap(location=>[location.label,location.title,...location.declarations.map(d=>d.name)]),
    ...libraryDeclarations.map(d=>d.name)].join(' ');
  return {id:item.id,category:item.category,categoryTitle,searchText,
    title:item.title,aliases:item.aliases,qualification:item.qualification,
    importance:levels[item.importance],locations,
    blockTypes:[...new Set(locations.map(l=>l.blockType))],
    paperStatus:!locations.length?'missing':locations.some(l=>l.blockType!=='Context')?'body':'context',
    leanStatus,checkedBlocks:checked.length,libraryDeclarations};
}).sort((a,b)=>b.importance-a.importance||a.title.localeCompare(b.title))};
// Reference information is a reviewed publication input, separate from topic coverage.
execFileSync('python3', [join(root, 'scripts/build_reference_inventory.py'), '--check'],
  {cwd: root, stdio: 'inherit'});
const bibliography = json('coverage/generated/references.json');
coverage.references = bibliography.items.map(item => {
  assert(item.categories.every(id => categories.some(category => category.id === id)),
    `Unknown reference topic area: ${item.key}`);
  return {...item, categoryTitle: item.categories.map(id =>
    categories.find(category => category.id === id).title).join(' · ')};
});
writeFileSync(join(generated,'coverage.json'),JSON.stringify(coverage)+'\n');
// Coverage data is embedded in the page, so its navigation URL also needs a
// content version. Include its renderer, style and script; no build-time cache keys.
const coverageScript=hash(join(website,'assets/coverage.js'));
const projectStyle=hash(join(website,'assets/project.css'));
const coveragePage=createHash('sha256').update([
  hash(join(generated,'coverage.json')),coverageScript,projectStyle,
  hash(join(website,'coverage.html')),hash(join(website,'_layouts/default.html')),
].join(':')).digest('hex');
writeFileSync(join(generated,'assets.json'),JSON.stringify({coverageScript,coveragePage,projectStyle})+'\n');
