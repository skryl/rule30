(function(rules,w,stop=400000,live=true){
const {date,launch,bword,wire}=eval(load("mock"));
const clock=wire(rules,w),f=clock.pair(),r=clock.pair();
const P=clock.P;let events=[],bells=[],n=0,input=w;
function adv(){for(let i=0;i<P;i++){if(live){r.update();f.update()}clock.step();if(live){r.after();f.after()}}}
let rw=false, rf=false, ff=false, mode='prep1',dir=16,x=0,rest='',started=false,zero=0;
adv(); r.arm();
function read(head,gap,flag){
 if(gap===false)return undefined;
 if(!flag){if(gap===1)return '1';if(gap===2){head.arm();return '?'}}
 else{if(gap===1)return '0';if(gap===4)return ''}
 throw Error('gap '+gap+' '+flag+' '+JSON.stringify(head.debug()));
}
function arm(){if(clock.age()!=date(n,w))throw Error('start clock '+clock.age()+'!='+date(n,w));f.arm();mode='read';ff=false}
function put(){if(rest.length===0)return arm();dir=16;mode='put1'}
while(clock.tick()<stop){
  adv();x+=dir;
  let t=clock.age(),rb=r.test(),fb=f.test(),bell=false;
  if(rb!==false){
    if(rw){bell=true}
    else{
      const bit=read(r,rb,rf)
      if(bit=='?')rf=true;
      else {rf=false;if(bit==''){rw=true;bell=true}}
    }
    r.arm();
  }
  if(bell){if(t!=8**(input.length+1)*2**bells.length)throw Error('rear '+t);bells.push(t)}
  if(mode=='prep1'&&bell){dir=-16;mode='prep2'}
  else if(mode=='prep2'&&bell){dir=16;mode='return'}
  else if(mode=='return'&&x==0){dir=0;arm()}
  else if(mode=='put1'&&bell){dir=-10-Number(rest[0]);mode='put2'}
  else if(mode=='put2'&&bell){dir=0;mode='put3'}
  else if(mode=='put3'&&bell){dir=16;mode='return2'}
  else if(mode=='return2'&&x==0){dir=0;w+=rest[0];rest=rest.slice(1);put()}
  else if(mode=='read'&&fb!==false){
    const bit=read(f,fb,ff)
    if(bit=='?'){ff=true}
    else{
      events.push({t,n,bit,w})
      if(bit!=w.slice(0,1))throw Error('head '+JSON.stringify(events))
      if(!bit){if(t!=24*8**n)throw Error('end clock');break}
      rest=bit=='1'?rules[n%rules.length]:''
      n++;w=w.slice(1);if(t!=date(n,w))throw Error('pop clock '+t+'!='+date(n,w));put()
    }
  }
}
return {rules,input,events,bells,tick:clock.tick(),f:f.debug(),r:r.debug(),mode}
})
