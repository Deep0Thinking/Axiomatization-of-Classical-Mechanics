import {readFileSync,writeFileSync,rmSync,mkdirSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';

export function prepareApi(website,graph){
  const root=resolve(website,'..');
  const manifest=JSON.parse(readFileSync(join(website,'reference/manifest.json'),'utf8'));
  const archive=join(website,'reference/api.tar.gz');
  const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
  assert.equal(hash(archive),manifest.sha256,'Documentation archive changed.');
  for(const [file,expected]of Object.entries(manifest.sourceHashes))
    assert.equal(hash(join(root,file)),expected,`Stale documentation: ${file}. Run export:api.`);
  const members=execFileSync('tar',['-tzf',archive],{encoding:'utf8'}).trim().split('\n').sort();
  assert.deepEqual(members,Object.keys(manifest.files).sort());
  assert(members.every(f=>!f.startsWith('/')&&!f.split('/').includes('..')),'Unsafe documentation path.');
  const output=join(website,'public/documentation');
  rmSync(output,{recursive:true,force:true});mkdirSync(output,{recursive:true});
  execFileSync('tar',['-xzf',archive,'-C',output]);
  for(const [file,expected]of Object.entries(manifest.files))
    assert.equal(hash(join(output,file)),expected,`Changed doc-gen4 output: ${file}`);
  const names=new Set(manifest.declarations.map(d=>d.name));
  for(const node of graph.nodes)assert(names.has(node.name),`Mapped declaration missing from documentation: ${node.name}`);
  writeFileSync(join(website,'_data/api.json'),JSON.stringify({generator:manifest.generator,revision:manifest.revision,modules:manifest.modules,declarations:manifest.declarations}));
  console.log(`Prepared default doc-gen4 documentation: ${manifest.modules.length} modules, ${manifest.declarations.length} declarations.`);
}
