import Rule30.QuickLibraryCourierBand

/-!
The front compares thirteen cells with a fixed pattern. On each ray
it compares, the disagreement bit becomes a literal switch address.
These observation dates depend only on the residue and two incoming
bits. The second addition also uses two fixed bits of the return law
and the current branch.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

structure Recall where
  see : Nat
  add : Nat
  sign : Bool
  pairAt : Nat

structure Plan where
  loadAt : Nat
  writeAt : Nat
  addAt : Nat
  sign : Bool
  c₀ : Recall
  c₁ : Recall
  d₀ : Recall
  d₁ : Recall
  e₀ : Recall
  e₁ : Recall

def Plan.recall (p : Plan) (a g k : Bool) : Recall :=
  if a then (if k then p.c₁ else p.c₀)
  else if g then (if k then p.e₁ else p.e₀)
  else if k then p.d₁ else p.d₀

def plan (d : Distance) (q b : Bool) : Plan :=
  match q,b,d.val with
  | false,false,0 => ⟨29,41,75,false,
      ⟨77,89,false,96⟩,⟨75,107,false,107⟩,⟨115,123,true,130⟩,⟨79,91,false,114⟩,⟨93,101,false,108⟩,⟨75,137,false,146⟩⟩
  | false,false,1 => ⟨6,32,100,false,
      ⟨100,104,false,147⟩,⟨112,120,false,121⟩,⟨120,124,false,129⟩,⟨108,114,true,116⟩,⟨100,106,false,114⟩,⟨136,146,true,146⟩⟩
  | false,false,2 => ⟨4,40,46,false,
      ⟨46,50,false,65⟩,⟨54,56,false,57⟩,⟨100,112,false,120⟩,⟨48,54,false,58⟩,⟨50,60,false,60⟩,⟨46,72,false,92⟩⟩
  | false,false,3 => ⟨0,56,80,false,
      ⟨104,108,false,109⟩,⟨80,84,false,94⟩,⟨84,94,false,98⟩,⟨80,102,false,120⟩,⟨86,98,false,105⟩,⟨82,116,false,131⟩⟩
  | false,false,4 => ⟨19,45,51,false,
      ⟨51,63,false,79⟩,⟨53,55,false,60⟩,⟨95,105,false,120⟩,⟨103,113,false,115⟩,⟨73,75,false,77⟩,⟨51,57,false,63⟩⟩
  | false,false,5 => ⟨32,54,60,false,
      ⟨60,90,false,91⟩,⟨62,72,false,82⟩,⟨110,118,false,118⟩,⟨68,96,false,103⟩,⟨64,66,false,71⟩,⟨60,66,true,87⟩⟩
  | false,false,6 => ⟨1,25,47,false,
      ⟨47,51,false,75⟩,⟨55,57,false,57⟩,⟨49,61,false,62⟩,⟨57,73,false,78⟩,⟨47,69,false,98⟩,⟨55,79,false,85⟩⟩
  | false,false,7 => ⟨3,17,49,false,
      ⟨49,53,false,58⟩,⟨59,63,false,68⟩,⟨63,67,false,87⟩,⟨49,115,false,119⟩,⟨61,75,false,102⟩,⟨51,89,false,96⟩⟩
  | false,false,8 => ⟨74,86,96,false,
      ⟨96,102,false,103⟩,⟨98,122,false,123⟩,⟨110,130,false,149⟩,⟨106,118,false,121⟩,⟨138,144,true,147⟩,⟨96,104,false,108⟩⟩
  | false,false,9 => ⟨6,38,68,false,
      ⟨70,130,false,131⟩,⟨68,88,false,92⟩,⟨106,112,false,122⟩,⟨84,128,false,134⟩,⟨72,74,false,76⟩,⟨68,124,false,153⟩⟩
  | false,false,10 => ⟨1,69,125,false,
      ⟨135,137,true,137⟩,⟨125,137,false,143⟩,⟨143,149,true,158⟩,⟨133,149,false,155⟩,⟨129,131,false,135⟩,⟨125,131,true,153⟩⟩
  | false,false,11 => ⟨3,23,39,false,
      ⟨39,43,false,50⟩,⟨51,59,false,70⟩,⟨45,47,false,47⟩,⟨39,53,false,54⟩,⟨73,103,false,110⟩,⟨69,71,false,77⟩⟩
  | false,false,_ => ⟨16,60,68,false,
      ⟨72,82,false,85⟩,⟨68,74,false,81⟩,⟨104,108,false,137⟩,⟨72,76,false,78⟩,⟨68,96,false,96⟩,⟨106,124,false,131⟩⟩
  | false,true,0 => ⟨28,54,62,false,
      ⟨64,66,false,94⟩,⟨62,74,false,74⟩,⟨72,76,false,93⟩,⟨106,126,false,126⟩,⟨62,68,false,70⟩,⟨78,84,false,91⟩⟩
  | false,true,1 => ⟨46,58,70,false,
      ⟨72,86,false,93⟩,⟨70,78,false,82⟩,⟨74,106,false,110⟩,⟨78,84,false,91⟩,⟨70,80,false,101⟩,⟨102,120,false,126⟩⟩
  | false,true,2 => ⟨4,26,78,false,
      ⟨88,94,false,107⟩,⟨78,102,false,103⟩,⟨88,106,false,128⟩,⟨78,86,false,93⟩,⟨84,90,false,90⟩,⟨136,138,false,147⟩⟩
  | false,true,3 => ⟨17,39,59,false,
      ⟨67,71,false,82⟩,⟨59,63,false,68⟩,⟨59,81,false,101⟩,⟨83,97,false,118⟩,⟨95,117,false,130⟩,⟨61,67,false,69⟩⟩
  | false,true,4 => ⟨37,97,107,false,
      ⟨107,125,false,134⟩,⟨117,137,false,139⟩,⟨129,141,false,144⟩,⟨143,155,false,155⟩,⟨119,133,false,141⟩,⟨107,113,true,113⟩⟩
  | false,true,5 => ⟨37,87,93,false,
      ⟨93,103,false,126⟩,⟨95,135,false,141⟩,⟨133,141,false,145⟩,⟨101,113,false,120⟩,⟨103,109,false,118⟩,⟨93,145,false,153⟩⟩
  | false,true,6 => ⟨3,9,17,false,
      ⟨25,35,false,51⟩,⟨17,21,false,36⟩,⟨19,29,false,30⟩,⟨31,59,false,64⟩,⟨17,23,false,39⟩,⟨53,63,false,70⟩⟩
  | false,true,7 => ⟨16,82,88,false,
      ⟨88,124,false,130⟩,⟨90,94,false,100⟩,⟨126,132,false,143⟩,⟨110,112,false,119⟩,⟨94,96,false,98⟩,⟨88,138,false,158⟩⟩
  | false,true,8 => ⟨55,61,67,false,
      ⟨67,71,false,80⟩,⟨87,91,false,92⟩,⟨77,93,false,97⟩,⟨69,75,false,78⟩,⟨71,97,false,103⟩,⟨67,79,false,80⟩⟩
  | false,true,9 => ⟨11,49,67,true,
      ⟨73,95,true,107⟩,⟨67,77,true,91⟩,⟨127,133,true,134⟩,⟨67,77,true,95⟩,⟨75,81,true,83⟩,⟨79,91,true,93⟩⟩
  | false,true,10 => ⟨16,32,52,false,
      ⟨56,106,false,110⟩,⟨52,58,false,59⟩,⟨70,106,false,109⟩,⟨100,106,true,126⟩,⟨52,60,false,71⟩,⟨62,88,false,91⟩⟩
  | false,true,11 => ⟨17,29,35,false,
      ⟨35,39,false,54⟩,⟨55,75,false,86⟩,⟨41,51,false,51⟩,⟨37,59,false,60⟩,⟨39,55,false,57⟩,⟨35,89,false,103⟩⟩
  | false,true,_ => ⟨14,20,50,false,
      ⟨50,80,false,85⟩,⟨52,54,false,54⟩,⟨50,70,false,72⟩,⟨58,60,false,65⟩,⟨90,108,false,131⟩,⟨56,64,false,74⟩⟩
  | true,false,0 => ⟨2,18,56,false,
      ⟨58,62,false,69⟩,⟨56,134,false,135⟩,⟨82,86,false,88⟩,⟨66,72,false,81⟩,⟨56,68,false,68⟩,⟨90,92,false,102⟩⟩
  | true,false,1 => ⟨30,62,70,false,
      ⟨70,74,false,74⟩,⟨78,80,false,80⟩,⟨78,82,false,95⟩,⟨100,104,false,106⟩,⟨94,116,false,130⟩,⟨70,108,false,108⟩⟩
  | true,false,2 => ⟨27,35,83,false,
      ⟨83,101,false,114⟩,⟨97,115,false,124⟩,⟨101,113,false,115⟩,⟨97,105,false,107⟩,⟨83,99,false,126⟩,⟨87,91,false,94⟩⟩
  | true,false,3 => ⟨0,6,12,false,
      ⟨12,18,false,21⟩,⟨14,32,false,42⟩,⟨32,46,false,58⟩,⟨20,62,false,66⟩,⟨40,42,false,44⟩,⟨12,18,false,37⟩⟩
  | true,false,4 => ⟨24,50,56,false,
      ⟨56,98,false,102⟩,⟨58,66,false,73⟩,⟨88,102,false,109⟩,⟨64,72,false,94⟩,⟨60,62,false,65⟩,⟨56,68,false,82⟩⟩
  | true,false,5 => ⟨4,84,92,false,
      ⟨92,112,false,113⟩,⟨94,100,false,103⟩,⟨116,128,true,146⟩,⟨108,110,false,124⟩,⟨92,132,false,134⟩,⟨122,124,false,126⟩⟩
  | true,false,6 => ⟨14,20,26,false,
      ⟨26,40,false,45⟩,⟨28,32,false,32⟩,⟨38,52,false,56⟩,⟨46,90,false,92⟩,⟨80,94,false,105⟩,⟨26,36,false,47⟩⟩
  | true,false,7 => ⟨1,19,29,false,
      ⟨59,61,false,105⟩,⟨29,55,false,58⟩,⟨69,87,false,92⟩,⟨47,99,false,108⟩,⟨29,81,false,85⟩,⟨43,45,false,48⟩⟩
  | true,false,8 => ⟨44,88,102,false,
      ⟨112,126,false,129⟩,⟨102,108,true,113⟩,⟨106,128,false,134⟩,⟨114,120,false,142⟩,⟨102,108,false,112⟩,⟨136,138,false,140⟩⟩
  | true,false,9 => ⟨13,19,37,false,
      ⟨37,41,false,49⟩,⟨47,51,false,54⟩,⟨37,77,false,86⟩,⟨79,99,false,131⟩,⟨43,45,false,75⟩,⟨39,133,false,133⟩⟩
  | true,false,10 => ⟨1,31,37,false,
      ⟨37,79,false,82⟩,⟨39,43,false,65⟩,⟨59,65,false,80⟩,⟨77,79,false,84⟩,⟨43,45,false,68⟩,⟨37,71,false,75⟩⟩
  | true,false,11 => ⟨8,14,46,false,
      ⟨46,50,false,50⟩,⟨74,80,false,80⟩,⟨46,82,false,83⟩,⟨50,70,false,74⟩,⟨52,60,false,68⟩,⟨48,86,false,89⟩⟩
  | true,false,_ => ⟨5,13,19,false,
      ⟨19,37,false,43⟩,⟨21,57,false,59⟩,⟨33,59,false,68⟩,⟨37,39,false,50⟩,⟨41,55,false,60⟩,⟨19,47,false,77⟩⟩
  | true,true,0 => ⟨6,58,106,false,
      ⟨124,134,false,145⟩,⟨106,110,false,121⟩,⟨112,114,false,116⟩,⟨108,126,false,141⟩,⟨106,140,false,149⟩,⟨120,122,false,125⟩⟩
  | true,true,1 => ⟨16,78,84,false,
      ⟨84,100,false,104⟩,⟨88,110,false,120⟩,⟨104,138,false,138⟩,⟨88,108,false,112⟩,⟨128,142,false,144⟩,⟨84,114,false,114⟩⟩
  | true,true,2 => ⟨53,77,87,false,
      ⟨87,91,false,126⟩,⟨99,105,false,110⟩,⟨89,105,false,131⟩,⟨95,97,false,99⟩,⟨87,111,false,113⟩,⟨91,101,false,109⟩⟩
  | true,true,3 => ⟨0,6,12,false,
      ⟨12,36,false,39⟩,⟨32,52,false,61⟩,⟨16,56,false,70⟩,⟨38,62,false,63⟩,⟨36,50,false,56⟩,⟨12,66,false,101⟩⟩
  | true,true,4 => ⟨17,75,83,false,
      ⟨97,101,false,101⟩,⟨83,111,false,114⟩,⟨93,121,false,126⟩,⟨119,139,false,146⟩,⟨83,91,false,94⟩,⟨89,107,false,113⟩⟩
  | true,true,5 => ⟨38,66,116,false,
      ⟨116,128,false,129⟩,⟨118,120,false,137⟩,⟨128,132,false,135⟩,⟨122,126,true,145⟩,⟨138,142,false,148⟩,⟨116,150,false,151⟩⟩
  | true,true,6 => ⟨15,37,63,false,
      ⟨63,67,false,77⟩,⟨87,97,false,99⟩,⟨69,75,false,93⟩,⟨65,107,false,118⟩,⟨67,95,false,107⟩,⟨63,79,false,96⟩⟩
  | true,true,7 => ⟨18,74,86,false,
      ⟨90,128,false,140⟩,⟨86,94,false,99⟩,⟨86,112,false,122⟩,⟨92,100,false,110⟩,⟨98,132,false,132⟩,⟨94,96,false,101⟩⟩
  | true,true,8 => ⟨13,29,77,false,
      ⟨77,97,false,98⟩,⟨79,83,false,86⟩,⟨113,143,false,153⟩,⟨77,97,false,99⟩,⟨81,83,false,85⟩,⟨91,125,false,134⟩⟩
  | true,true,9 => ⟨38,60,112,false,
      ⟨112,116,true,122⟩,⟨134,138,false,144⟩,⟨136,138,false,150⟩,⟨132,138,true,139⟩,⟨112,118,false,137⟩,⟨120,142,false,152⟩⟩
  | true,true,10 => ⟨12,52,70,false,
      ⟨70,84,false,97⟩,⟨80,96,false,120⟩,⟨124,128,false,129⟩,⟨70,84,false,95⟩,⟨96,112,false,113⟩,⟨92,104,false,110⟩⟩
  | true,true,11 => ⟨8,14,38,false,
      ⟨46,58,false,59⟩,⟨38,42,false,44⟩,⟨62,66,false,71⟩,⟨68,98,false,120⟩,⟨38,44,false,50⟩,⟨64,74,false,85⟩⟩
  | true,true,_ => ⟨10,34,64,false,
      ⟨78,116,false,119⟩,⟨64,68,false,68⟩,⟨100,102,false,104⟩,⟨64,68,true,72⟩,⟨66,72,false,78⟩,⟨110,118,false,121⟩⟩

def nominal (d : Distance) := (0x10e07 : Nat).testBit (16-d.val)

def previous (x : Bits) (g k : Bool) :=
  if x.1 then x.2.1 ^^ k else x.2.2 ^^ (g && x.2.1) ^^ k

def polarity (s : Keys) (a : Bool) :=
  let (u,v,g,w,h) := s
  if a then !v else !(w ^^ h ^^ (g && (u ^^ v)))

theorem reconnect (x : Bits) (s : Keys) :
    let z := Seal.map true s x
    previous z s.2.2.1 (polarity s z.1)=Seal.choose x.1 (Seal.flip x) := by
  rcases x with ⟨a,c,d⟩
  rcases s with ⟨u,v,g,w,h⟩
  decide +revert +kernel

theorem dates (d : Distance) (q b a g k : Bool) :
    let p := plan d q b
    let f := p.recall a g k
    p.loadAt<p.writeAt ∧ p.writeAt<p.addAt ∧ p.addAt≤f.see ∧ f.see<f.add ∧ f.add≤f.pairAt ∧ f.pairAt≤158 := by
  cases q <;> cases b <;> decide +revert +kernel

theorem basic (d : Distance) (q b : Bool) :
    let p := plan d q b
    p.loadAt<p.writeAt ∧ p.writeAt<p.addAt ∧ p.addAt<160 := by
  have h := dates d q b false false false
  dsimp only at h ⊢
  omega

end Rule30.Quick.Seven.Library.Rank
