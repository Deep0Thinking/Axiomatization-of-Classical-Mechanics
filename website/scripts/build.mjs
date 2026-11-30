import {cpSync,readdirSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {site,base,paperTitle,repository,authorProfile} from '../site.config.mjs';

const website=resolve(dirname(fileURLToPath(import.meta.url)),'..');
const run=(cmd,args)=>execFileSync(cmd,args,{cwd:website,stdio:'inherit'});
// Keep the established export scripts and Jekyll's metadata in agreement.
const config=JSON.parse(execFileSync('ruby',['-ryaml','-rjson','-e',
  'puts JSON.generate(YAML.load_file("_config.yml"))'],{cwd:website,encoding:'utf8'}));
assert.equal(config.url,site);
assert.equal(config.baseurl+'/',base);
assert.equal(config.title,paperTitle);
assert.equal(config.repository_url,repository);
assert.equal(config.author_url,authorProfile);
assert.equal(config.theme,'jekyll-theme-cayman');
run('node',['scripts/prepare-data.mjs']);
run('bundle',['exec','jekyll','build','--strict_front_matter']);
const dist=join(website,'dist');
// Jekyll only builds the small project pages. Copy checked native documentation
// afterwards so Liquid never processes its HTML or mathematical content.
for(const file of readdirSync(join(website,'public')))
  cpSync(join(website,'public',file),join(dist,file),{recursive:true});
run('node',['scripts/check.mjs']);
