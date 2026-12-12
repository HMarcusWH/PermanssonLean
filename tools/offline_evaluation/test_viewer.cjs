'use strict';
// Browser-free smoke test for data, panel rendering and controls. This does not inspect a live layout.
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm'),crypto=require('node:crypto'),assert=require('node:assert/strict');
assert.equal(process.argv.length,3,'Provide the generated kit directory');
const root=path.resolve(process.argv[2]);
const src=path.join(root,'cases');
const html=fs.readFileSync(path.join(root,'Permansson-47-Examples.html'),'utf8');
const data=html.match(/<script id="data" type="application\/json">([\s\S]*?)<\/script>/)[1];
const program=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const css=html.match(/<style>([\s\S]*?)<\/style>/)[1];
const sum=(s,encoding='hex')=>crypto.createHash('sha256').update(s).digest(encoding);
assert(html.includes("script-src 'sha256-"+sum(program,'base64')+"'"));
assert(html.includes("style-src 'sha256-"+sum(css,'base64')+"'"));
assert(!/https?:|<a\s|<link\s|<form|<iframe|<img|<object| type="file"| src=| href=|@import|url\(/i.test(html));
assert(!/eval\(|new Function|innerHTML|fetch\(|XMLHttpRequest|sendBeacon|WebSocket|localStorage|fileReader|import\(/i.test(program));
class Tag{
 constructor(tag){this.tagName=tag;this.listeners={};this.children=[];this.dataset={};this.attrs={};this.value='';this.checked=false;this.hidden=false;this.classList={toggle:(token,v)=>this.className=v?token:''};}
 append(...nodes){for(const node of nodes)this.children.push(node);}
 replaceChildren(...nodes){this.children=nodes;}
 get textContent(){return this.children.map(node=>typeof node==='string'?node:node.textContent).join('');}
 set textContent(s){this.children=[s];}
 addEventListener(name,fn){this.listeners[name]=fn;}
 setAttribute(name,val){this.attrs[name]=val;}
 removeAttribute(name){delete this.attrs[name];}
 getBoundingClientRect(){return {top:0,bottom:9};}
 focus(){}
 trigger(name){assert(this.listeners[name]);this.listeners[name]();}
}
const items={},views=[];
for(const match of html.matchAll(/<(\w+)\b([^>]*?)>/g)){
 const id=match[2].match(/\bid="([^"]*)"/)?.[1],view=match[2].match(/\bdata-view="([^"]*)"/)?.[1];
 if(id||view){
  const node=new Tag(match[1]);node.hidden=/\bhidden\b/.test(match[2]);
  if(id){assert(!items[id]);items[id]=node;}
  if(view){node.dataset.view=view;views.push(node);}
 }
}
items.data.textContent=data;
const document={
 getElementById(id){assert(items[id],id);return items[id];},
 querySelectorAll(s){assert.equal(s,'[data-view]');return views;},
 createDocumentFragment(){return new Tag('fragment');},
 createElement(name){return new Tag(name);},
 createRange(){return {selectNodeContents(){}};}
};
const window={getSelection(){return{removeAllRanges(){},addRange(){}};}};
// Never execute JS supplied by the kit. Compare the bytes and run only our source.
const code=fs.readFileSync(path.join(__dirname,'viewer.js'),'utf8');
assert.equal(program,code);
vm.runInNewContext(code,{document,window});
const db=JSON.parse(data);
assert.equal(db.cases.length,47);
assert.equal(items.list.children.length,47);
assert.equal(items.name.textContent,'Observe-first policy');
assert(items.metrics.textContent.includes('55/64'));
assert(items.metrics.textContent.includes('7/64'));
const chooseView=v=>views.find(el=>el.dataset.view===v).trigger('click');
let fields=0,sourceCount=0,highlights=0;
for(const c of db.cases){
 assert.match(c.id,/^[a-z][a-z0-9_]{0,100}$/);
 items.picker.value=c.id;items.picker.trigger('change');
 assert.equal(items.filename.textContent,c.id+'.receipt');
 const receipt=JSON.parse(c.receipt);
 assert.equal(sum(c.request),receipt.request_bytes_sha256);
 assert.equal(sum(c.receipt),c.sha);
 chooseView('result');
 assert.deepEqual(JSON.parse(items.content.textContent),receipt.result);
 for(const key of Object.keys(receipt.result)){
  items.field.value=key;items.field.trigger('change');
  assert.deepEqual(JSON.parse(items.content.textContent),receipt.result[key]);fields++;
 }
 for(const [k,v] of [['request',c.request],['receipt',c.receipt]]){
  assert.equal(fs.readFileSync(path.join(src,c.id+'.'+k),'utf8'),v);
  items.raw.checked=false;chooseView(k);
  assert.deepEqual(JSON.parse(items.content.textContent),JSON.parse(v));
  items.raw.checked=true;items.raw.trigger('change');
  assert.equal(items.content.textContent,v);
 }
 function compact(x){return typeof x==='string'?x:Array.isArray(x)?'['+x.map(compact).join(', ')+']':JSON.stringify(x);}
 for(const [n,[label,p]] of c.fields.entries()){
  const exact=p.split('.').reduce((obj,part)=>obj[part],receipt.result);
  assert.equal(items.metrics.children[n].children[1].textContent,compact(exact));highlights++;
 }
 assert.equal(items.source.hidden,!receipt.generated_source);
 if(receipt.generated_source){
  chooseView('source');
  assert.equal(items.content.textContent,receipt.generated_source);
  assert.equal(sum(items.content.textContent),receipt.generated_source_sha256);
  sourceCount++;
 }
}
assert.equal(sourceCount,17);
let filters=0;
for(const p of ['',...Object.keys(db.profiles)])for(const m of ['',...Object.keys(db.modes)]){
 items.profile.value=p;items.mode.value=m;items.mode.trigger('change');
 const count=db.cases.filter(c=>(!p||c.profile===p)&&(!m||c.mode===m)).length;
 assert.equal(items.list.children.length,count);
 assert.equal(items.empty.hidden,count>0);
 assert.equal(items.details.hidden,count===0);filters++;
}
items.reset.trigger('click');items.query.value='signed endpoint';items.query.trigger('input');
assert.equal(items.list.children.length,4);
items.query.value='not-in-archive-99999';items.query.trigger('input');
assert(!items.empty.hidden);items.showAll.trigger('click');
items.list.children[0].trigger('click');
assert.equal(items.prev.disabled,true);
items.next.trigger('click');assert.equal(items.picker.value,'belief_receiving_source');
chooseView('source');items.next.trigger('click');
assert(items.source.hidden);assert.equal(items.picker.value,'benchmark_kite_ae');
assert.deepEqual(JSON.parse(items.content.textContent),JSON.parse(db.cases[2].receipt).result);
items.prev.trigger('click');items.wrap.checked=false;items.wrap.trigger('change');
assert.equal(items.content.className,'nowrap');items.selectText.trigger('click');
console.log(JSON.stringify({artifact_sha256:sum(html),verified_pairs:db.cases.length,generated_source_texts:sourceCount,
   exact_result_fields:fields,highlights,filter_combinations:filters,raw_matches:true,no_external_calls:true,
   test:'Node DOM stub, no browser or model execution',peak_RSS_KiB:process.resourceUsage().maxRSS}));
