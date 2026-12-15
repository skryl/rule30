(function(){
const bword=(w)=>[...w].reverse().reduce((n,b)=>8*n+4+2*Number(b),0);
const launch=(n,w)=>8**n*(1+bword(w)), date=(n,w)=>16*8**(n+w.length)+launch(n,w)+8**n;
function wire(rules,w){
  let records=rules.map(rule=>bword(rule)/2),width=Math.max(1,Math.ceil(Math.log2(Math.max(...records)+1)));
  let data=records.map(v=>v.toString(2).padStart(width,'0').split('').reverse().join('')).join('');
  let d=data.length,P=(2**Math.max(1,d))*16,source=2,depth=200;
  let z=BigInt('0b1'+data.split('').reverse().join('')+'1')<<BigInt(depth),s=launch(0,w),tick=0;
  function step(){tick++; z^=(z>>1n)|(z>>2n)}
  for(let i=0;i<s*P+1;i++)step();
  function bit(a){if(a>depth)throw "Out of bounds";return Number((z>>BigInt(depth-a))&1n)}
  function narrow(a){if(a<source||!bit(source)||!bit(-d-1))throw Error('strobe header');return ((z>>BigInt(depth-a))&((1n<<BigInt(a-source))-1n))==0n}
  function age(){return (tick-1)/P}
  const pair=()=>{
    let a=source,state='off',r=0,sig=false;
    const arm=()=>{r=0; state='go'}
    function update(){
      if(state=='go'&&bit(a))state=bit(a+1)?'left':'wave';
      if(state=='wave'){
        const lo=bit(a+1),hi=bit(a)
        if(lo===0&&hi===1)a+=2;
        else throw Error('wave');
      }
    }
    function after(){
      if(state!='wave')return;
      const lo=bit(a+1),hi=bit(a)
      if(lo==0 && hi==1)return;
      if(lo&&hi)state='left';
      else state='right'
    }
    function test(){
      if(state=='off')return false;
      r=(r+1)%7;
      const sig=(state=='left'||state=='right')&&narrow(a+Number(state=='left'))
      if(!sig)return false;
      state='off';
      return r;
    }
    return {arm,update,after,test,debug:()=>({a,state,r})}
  }
  return {step,d,P,s,tick:()=>tick,age,pair};
}
return {date,launch,bword,wire};
})()
