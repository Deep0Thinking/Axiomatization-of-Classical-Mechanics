import {readFileSync,rmSync,mkdirSync,readdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';

export function prepareBlueprint(website){
  const root=resolve(website,'..');
  const manifest=JSON.parse(readFileSync(join(website,'reference/blueprint-manifest.json'),'utf8'));
  const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
  const archive=join(website,'reference/blueprint.tar.gz');
  assert.equal(hash(archive),manifest.sha256,'Verso Blueprint archive changed.');
  for(const [file,expected] of Object.entries(manifest.sourceHashes))
    assert.equal(hash(join(root,file)),expected,`Stale Verso Blueprint: ${file}. Run npm run export:blueprint --prefix website.`);
  const members=execFileSync('tar',['-tzf',archive],{encoding:'utf8'}).trim().split('\n').sort();
  assert.deepEqual(members,Object.keys(manifest.files).sort(),'Unexpected archive member.');
  assert(members.every(f=>!f.startsWith('/')&&!f.split('/').includes('..')),'Unsafe archive path.');
  const output=join(website,'public/blueprint');
  rmSync(output,{recursive:true,force:true});mkdirSync(output,{recursive:true});
  execFileSync('tar',['-xzf',archive,'-C',output]);
  for(const [file,expected] of Object.entries(manifest.files))assert.equal(hash(join(output,file)),expected,`Changed Verso asset: ${file}`);
  assert.equal(readdirSync(output,{recursive:true}).filter(f=>Object.hasOwn(manifest.files,f)).length,members.length);
  console.log(`Prepared Verso Blueprint: ${manifest.paperBlocks} paper blocks, ${manifest.declarations} native nodes.`);
}
