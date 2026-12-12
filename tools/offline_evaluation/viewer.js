
'use strict';
const byId=id=>document.getElementById(id);
const db=JSON.parse(byId('data').textContent);
const {cases,profiles,modes}=db;
const pad=n=>String(n).padStart(2,'0');
const normalize=s=>s.toLowerCase().replace(/[_./–·-]+/g,' ').replace(/\s+/g,' ').trim();
const text=(id,value)=>{byId(id).textContent=value;};
const make=(tag,content,cl)=>{
  const el=document.createElement(tag);
  if(content!==undefined)el.textContent=content;
  if(cl)el.className=cl;
  return el;
};
const option=(select,value,label)=>{
  const o=make('option',label);
  o.value=value;
  select.append(o);
};
const boundaries={
 exact_numeric:'The receipt records a numerical check within this scope.',
 interval_numeric:'The bounds enclose the value. Read the threshold decision separately.',
 conditional_numeric:'The numerical result depends on the sampling assumptions in the request.',
 data_correspondence:'The receipt checks the declared representation of the data.',
 evidence_only:'This record provides a source reference only.',
 receiving_source:'The receipt includes generated Lean source. No proof ran in this receipt.'
};
function compact(x){
 if(typeof x==='string')return x;
 if(Array.isArray(x))return '['+x.map(compact).join(', ')+']';
 return JSON.stringify(x);
}
function getField(value,path){return path.split('.').reduce((obj,part)=>obj[part],value);}
function addPair(parent,key,value,tip){
  const dt=make('dt',key);
  const dd=make('dd',value);
  if(tip){dt.title=tip;dd.title=tip;}
  parent.append(dt,dd);
  return dd;
}
function setupFilters(){
  for(const [id,names] of [['profile',profiles],['mode',modes]]){
    const select=byId(id);
    for(const [key,label] of Object.entries(names).sort((a,b)=>a[1].localeCompare(b[1],'en'))){
      option(select,key,label);
    }
    select.value='';
    select.addEventListener('change',filter);
  }
  cases.forEach((c,i)=>{
    c.no=pad(i+1);
    c.search=normalize([c.id,c.no,c.title,c.profile,c.mode,profiles[c.profile],modes[c.mode],c.note,JSON.parse(c.receipt).scope].join(' '));
  });
}
let current=null,shown=[],receipt=null,view='result';
const buttons=Array.from(document.querySelectorAll('[data-view]'));
const field=byId('field'),list=byId('list'),picker=byId('picker');
function filter(){
  const profile=byId('profile').value,mode=byId('mode').value;
  const terms=normalize(byId('query').value).split(' ');
  shown=cases.filter(c=>(!profile||c.profile===profile)&&(!mode||c.mode===mode)&&terms.every(term=>c.search.includes(term)));
  list.replaceChildren();picker.replaceChildren();
  for(const c of shown){
    const button=make('button',undefined,'entry');
    button.dataset.id=c.id;
    const label=make('span');
    label.append(make('strong',c.title),make('small',modes[c.mode]));
    button.title=c.id;
    button.append(make('span',c.no,'serial'),label);
    button.addEventListener('click',()=>choose(c));
    list.append(button);
    option(picker,c.id,c.no+' · '+c.title+' — '+modes[c.mode]);
  }
  const empty=!shown.length;
  text('count',shown.length+' of '+cases.length+' examples');
  byId('empty').hidden=!empty;
  byId('details').hidden=empty;
  picker.disabled=empty;
  if(empty){option(picker,'','No matches');current=null;receipt=null;return;}
  choose(shown.includes(current)?current:shown[0]);
}
function choose(c){
  if(!c||!shown.includes(c))return;
  current=c;
  receipt=JSON.parse(c.receipt);
  const position=shown.indexOf(c);
  byId('prev').disabled=position===0;
  byId('next').disabled=position===shown.length-1;
  picker.value=c.id;
  for(const item of list.children){
    const yes=item.dataset.id===c.id;
    if(yes){
      item.setAttribute('aria-current','true');
      const parent=list.getBoundingClientRect(),box=item.getBoundingClientRect();
      if(box.top<parent.top)list.scrollTop-=parent.top-box.top+4;
      else if(box.bottom>parent.bottom)list.scrollTop+=box.bottom-parent.bottom+4;
    }else item.removeAttribute('aria-current');
  }
  text('number','No. '+c.no);text('badge',modes[c.mode]);text('profileName',profiles[c.profile]);
  text('name',c.title);text('summary',c.note);text('filename',c.id+'.receipt');
  text('scope',receipt.scope.replaceAll('_',' ')+'.');
  text('boundary',boundaries[c.mode]+(c.mode==='receiving_source'&&receipt.status.interval==='ENCLOSURE_ONLY'?' The numerical bounds are enclosures.':''));
  const metrics=byId('metrics');
  metrics.replaceChildren();
  for(const [label,path] of c.fields){
    const value=compact(getField(receipt.result,path));
    const el=make('div',undefined,'metric');
    const dd=addPair(el,label,value,'result.'+path);
    if(value.length>23)dd.className='longer';
    else if(value.length>9)dd.className='long';
    metrics.append(el);
  }
  const meta=byId('meta');
  meta.replaceChildren();
  const pairs=[['Case ID',c.id],['Commit',db.commit],['Recorded lane',db.lane],
    ['Profile',receipt.profile],['Mode',receipt.mode],['Scope',receipt.scope],
    ['Request SHA-256',receipt.request_bytes_sha256],['Receipt SHA-256',c.sha],
    ['Inventory SHA-256',db.inventory]];
  if(receipt.generated_source_sha256)pairs.push(['Source SHA-256',receipt.generated_source_sha256]);
  for(const [label,path] of c.fields)pairs.push([label,'result.'+path]);
  for(const [name,value] of pairs)addPair(meta,name,value);
  for(const [name,value] of Object.entries(receipt.status))addPair(meta,name.replaceAll('_',' '),value);
  for(const [name,value] of Object.entries(receipt.authority))addPair(meta,name.replaceAll('_',' '),String(value));
  field.replaceChildren();
  option(field,'','Complete result');
  for(const key of Object.keys(receipt.result))option(field,key,key);
  field.value='';
  byId('source').hidden=!receipt.generated_source;
  if(view==='source'&&!receipt.generated_source)view='result';
  render();
}
function syntax(panel,s){
  if(s.length>38000){panel.textContent=s;return;}
  const frag=document.createDocumentFragment();
  const pattern=/"(?:\\.|[^"\\])*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null/g;
  let index=0;
  for(const match of s.matchAll(pattern)){
    const token=match[0],start=match.index,end=start+token.length;
    frag.append(s.slice(index,start));
    const kind=token[0]==='"'?(s[end]===':'?'key':'str'):'primitive';
    frag.append(make('span',token,kind));
    index=end;
  }
  frag.append(s.slice(index));
  panel.replaceChildren(frag);
}
function render(){
  if(!current)return;
  for(const b of buttons)b.setAttribute('aria-pressed',String(b.dataset.view===view));
  const rawEnabled=view==='request'||view==='receipt';
  byId('fieldLabel').hidden=view!=='result';
  byId('rawLabel').hidden=!rawEnabled;
  const panel=byId('content');
  const raw=rawEnabled&&byId('raw').checked;
  let output='',hint='';
  if(view==='source'){
    output=receipt.generated_source;
    hint=current.id+'.lean · Generated source shown as text only.';
  }else if(view==='result'){
    output=JSON.stringify(field.value?receipt.result[field.value]:receipt.result,null,2);
    hint=(field.value?'result.'+field.value:'result')+' · Recorded JSON. Fractions retain their original precision.';
  }else{
    output=raw?current[view]:JSON.stringify(JSON.parse(current[view]),null,2);
    hint=current.id+'.'+view+(raw?' · Original file text, including whitespace.':' · Formatted for reading. Choose Original text for the saved file contents.');
  }
  if(raw||view==='source')panel.textContent=output;
  else syntax(panel,output);
  panel.scrollTop=0;panel.scrollLeft=0;
  panel.setAttribute('aria-label',current.title+' · '+view);
  text('panelHint',hint);
  text('announcement',current.no+' '+current.title+', '+modes[current.mode]+', showing '+view+(view==='result'&&field.value?' '+field.value:''));
}
function reset(){
  for(const id of ['query','profile','mode'])byId(id).value='';
  filter();byId('query').focus();
}
byId('query').addEventListener('input',filter);
byId('reset').addEventListener('click',reset);
byId('showAll').addEventListener('click',reset);
picker.addEventListener('change',()=>choose(shown.find(c=>c.id===picker.value)));
byId('prev').addEventListener('click',()=>choose(shown[shown.indexOf(current)-1]));
byId('next').addEventListener('click',()=>choose(shown[shown.indexOf(current)+1]));
for(const b of buttons)b.addEventListener('click',()=>{
  if(!b.hidden){view=b.dataset.view;render();}
});
field.addEventListener('change',render);
byId('raw').addEventListener('change',render);
byId('wrap').addEventListener('change',()=>byId('content').classList.toggle('nowrap',!byId('wrap').checked));
byId('selectText').addEventListener('click',()=>{
  const panel=byId('content'),range=document.createRange(),selection=window.getSelection();
  panel.focus({preventScroll:true});range.selectNodeContents(panel);
  selection.removeAllRanges();selection.addRange(range);
  text('announcement','Text selected. Use your device’s Copy command.');
});
setupFilters();
byId('query').value='';
byId('wrap').checked=true;
byId('raw').checked=false;
byId('app').hidden=false;
filter();
