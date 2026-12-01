import {readFileSync,writeFileSync,mkdirSync,rmSync,readdirSync,cpSync,existsSync,statSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {resolve,dirname,join} from 'node:path';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import assert from 'node:assert/strict';
const require=createRequire(import.meta.url);
try{require.cache[require.resolve('canvas')]={exports:{createCanvas:undefined},loaded:true};}catch{}
const {JSDOM}=require('jsdom');
const website=resolve(dirname(fileURLToPath(import.meta.url)),'..');
const root=resolve(website,'..');
const build=join(root,'tmp/native-docgen');
const output=join(build,'doc');
const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
const revision=execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim();
// Source links belong to the checkout being documented, including private copies and forks.
const originRemote=execFileSync('git',['remote','get-url','origin'],{cwd:root,encoding:'utf8'}).trim();
const originUrl=new URL(originRemote.replace(/^git@github\.com:/,'https://github.com/'));
assert.equal(originUrl.hostname,'github.com','API source links require a GitHub origin');
const repository='https://github.com'+originUrl.pathname.replace(/\.git$/,'').replace(/\/$/,'');
const audit=JSON.parse(readFileSync(join(root,'formalization/validation/last-run.json'),'utf8'));
for(const [file,expected]of Object.entries(audit.sourceHashes))
  assert.equal(hash(join(root,'formalization',file)),expected,`Refresh the Lean audit first: ${file}`);
const sourceFiles=[...Object.keys(audit.sourceHashes).filter(f=>f==='AOCM.lean'||f.startsWith('AOCM/')).map(f=>'formalization/'+f),
  'formalization/lean-toolchain','formalization/lake-manifest.json','formalization/docbuild/lean-toolchain',
  'formalization/docbuild/lakefile.toml','formalization/docbuild/lake-manifest.json','formalization/docbuild/Export.lean','website/scripts/export-api.mjs'];
// Published source links must resolve to exactly the files used for this build.
for(const file of sourceFiles){
  const committed=execFileSync('git',['show',`${revision}:${file}`],{cwd:root});
  assert(readFileSync(join(root,file)).equals(committed),`Commit source changes before exporting API documentation: ${file}`);
}
// The exporter loads AOCM modules dynamically; Lake cannot infer this dependency.
execFileSync('lake',['build','AOCM'],{
  cwd:join(root,'formalization'),stdio:'inherit',env:{...process.env,LEAN_NUM_THREADS:'2'}
});
rmSync(build,{recursive:true,force:true});mkdirSync(build,{recursive:true});
execFileSync('lake',['exe','aocm-export',build,`${repository}/blob/${revision}`],{
  cwd:join(root,'formalization/docbuild'),stdio:'inherit',env:{...process.env,LEAN_NUM_THREADS:'2'}
});
const modules=JSON.parse(readFileSync(join(build,'aocm-modules.json'),'utf8'));
const moduleFiles=new Set(modules.map(m=>m.name.replaceAll('.','/')+'.html'));
const anchors=new Map([...moduleFiles].map(file=>{
  const dom=new JSDOM(readFileSync(join(output,file),'utf8'));
  const ids=new Set([...dom.window.document.querySelectorAll('[id]')].map(e=>e.id));
  dom.window.close();return [file,ids];
}));
// Keep upstream HTML, CSS and scripts. Only resolve dependency URLs and links
// to generated helpers whose parent declaration owns the rendered API anchor.
const origin='https://docgen.invalid/';
function resolveLink(href,file){
  if(href==='#top')return href;
  if(/^(?:https?:|mailto:|javascript:)/.test(href))return href;
  const url=new URL(href,origin+file);
  const target=decodeURIComponent(url.pathname.slice(1));
  if(moduleFiles.has(target)&&url.hash){
    let anchor=decodeURIComponent(url.hash.slice(1));
    while(anchor&&!anchors.get(target).has(anchor))anchor=anchor.includes('.')?anchor.slice(0,anchor.lastIndexOf('.')):'';
    if(anchor)return href.split('#')[0]+'#'+encodeURIComponent(anchor);
    return `${repository}/blob/${revision}/formalization/${target.replace(/\.html$/,'.lean')}`;
  }
  if(target.endsWith('.html')&&!moduleFiles.has(target)&&!existsSync(join(output,target)))
    return url.hash
      ? 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern='+encodeURIComponent(decodeURIComponent(url.hash.slice(1)))
      : 'https://leanprover-community.github.io/mathlib4_docs/'+target;
  return href;
}
for(const file of readdirSync(output,{recursive:true}).filter(f=>f.endsWith('.html'))){
  const path=join(output,file),original=readFileSync(path,'utf8');
  const fixed=original.replace(/href="([^"]*)"/g,(_,href)=>`href="${resolveLink(href,file)}"`);
  if(original!==fixed)writeFileSync(path,fixed);
}
// Native search and import navigation also refer to external modules.
const indexPath=join(output,'declarations/declaration-data.bmp');
const index=JSON.parse(readFileSync(indexPath,'utf8'));
for(const info of Object.values(index.modules))info.url=resolveLink(info.url,'index.html');
writeFileSync(indexPath,JSON.stringify(index));
const packageRoot=join(root,'formalization/docbuild/.lake/packages/doc-gen4');
cpSync(join(packageRoot,'LICENSE'),join(output,'LICENSE'));
const nativeAssets=Object.fromEntries(readdirSync(output).filter(f=>f.endsWith('.css')||f.endsWith('.js')).map(f=>[f,hash(join(output,f))]));
for(const [file,expected]of Object.entries(nativeAssets))
  assert.equal(hash(join(packageRoot,'static',file)),expected,`Default doc-gen4 asset changed: ${file}`);
const packageManifest=JSON.parse(readFileSync(join(root,'formalization/docbuild/lake-manifest.json'),'utf8'));
const generator=packageManifest.packages.find(p=>p.url==='https://github.com/leanprover/doc-gen4');
const authoredSourceHashes=Object.fromEntries(sourceFiles.map(f=>[f,hash(join(root,f))]));
const generatedInputHashes={'formalization/validation/last-run.json':hash(join(root,'formalization/validation/last-run.json'))};
const sourceHashes={...authoredSourceHashes,...generatedInputHashes};
const files=Object.fromEntries(readdirSync(output,{recursive:true}).filter(f=>statSync(join(output,f)).isFile()).sort().map(f=>[f,hash(join(output,f))]));
const publishedModules=modules.map(m=>({name:m.name,path:'documentation/'+m.name.replaceAll('.','/')+'.html'}));
const declarations=modules.flatMap(m=>m.declarations.filter(d=>anchors.get(m.name.replaceAll('.','/')+'.html').has(d.info.name)).map(d=>({name:d.info.name,kind:d.info.kind,module:m.name,href:'documentation/'+m.name.replaceAll('.','/')+'.html#'+encodeURIComponent(d.info.name)})));
mkdirSync(join(website,'reference'),{recursive:true});
const archive=join(website,'reference/api.tar.gz');
// Normalize archive metadata so identical output produces identical snapshots.
execFileSync('python3',['-c',`import gzip,io,tarfile,sys
from pathlib import Path
root=Path(sys.argv[1]); buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.PAX_FORMAT) as out:
 for p in sorted(root.rglob('*')):
  if not p.is_file(): continue
  data=p.read_bytes(); info=tarfile.TarInfo(str(p.relative_to(root)))
  info.size=len(data); info.mode=0o644; info.mtime=0
  out.addfile(info,io.BytesIO(data))
Path(sys.argv[2]).write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))`,output,archive]);
writeFileSync(join(website,'reference/manifest.json'),JSON.stringify({generator:{name:'doc-gen4',revision:generator.rev},revision,sha256:hash(archive),sourceHashes,authoredSourceHashes,generatedInputHashes,files,nativeAssets,modules:publishedModules,declarations},null,2)+'\n');
console.log(`Saved default doc-gen4 site: ${publishedModules.length} modules, ${declarations.length} declarations, ${Object.keys(files).length} files.`);
