import Rule30.FastReturn

/-!
The left controller for the faster return. Each packed column has
ten bits in temporal order. A local check verifies the seam to the
next period at displacement −6 and the period-14 tail beginning at
column 105.
-/
namespace Rule30.FastReturn
open Motion ReturnMemory

private def table : Nat := 0x9933a74e91264cd9d3a74993267ce9d2a4c99b3b74411f606fe803fe0afc803fe15f92a72c0df857c55d91a7ac0df86bc21cfa80bfb037f4a9c8539636f69431e30f7d451e71178541984711664ccddc50c7dc05fd556451c05f1167ad4993a6accdd853c75c95c65296b6f6843de0afc813fa2af2c0df2461ee52d09b3a60ef8abf250e729632e72e8a833a0bf206fed52409f31

private def index (n : Nat) := if n<105 then n else 105+(n-105)%14

def column (n t : Nat) := table.testBit (10*index n+t)
def ether (n : Nat) := (0x34c3:Nat).testBit (n%14)

private def line (t : Nat) : Tape :=
  if t=10 then place (fun i => column i 0) shoulder else fun i => column i t

private def prior (n t : Nat) :=
  if n=0 then (142:Nat).testBit t else column (n-1) t

private theorem wrap (n t : Nat) (h : 105≤n) : column (n+14) t=column n t := by
  unfold column index
  rw [if_neg (by omega : ¬n+14<105),if_neg (by omega : ¬n<105),
    show (n+14-105)%14=(n-105)%14 by omega]

private theorem wrap_line (n t : Nat) (h : 111≤n) : line t (n+14)=line t n := by
  rw [line]
  split
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤n by omega)
    rw [show 6+m+14=m+14+6 by omega,Nat.add_comm 6 m]
    exact wrap m 0 (by omega)
  exact wrap n t (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem valid : ∀ n : Fin 125, ∀ t : Fin 10,
    column (n.val+1) t.val=localRule (line (t.val+1) n.val)
      (column n.val t.val) (prior n.val t.val) := by decide +kernel

private theorem equation (n t : Nat) (ht : t<10) :
    column (n+1) t=localRule (line (t+1) n) (column n t) (prior n t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<125
    · exact valid ⟨n,small⟩ ⟨t,ht⟩
    let i := n-14
    have h : 111≤i := by unfold i;omega
    have old := ih i (by unfold i;omega)
    have e : prior (i+14) t=prior i t := by
      rw [prior,prior,if_neg (by omega : ¬i+14=0),if_neg (by omega : ¬i=0),
        show i+14-1=i-1+14 by omega,wrap _ _ (by omega)]
    rw [show n=i+14 by unfold i;omega,show i+14+1=i+1+14 by omega,wrap _ _ (by omega),
      wrap_line i _ h,wrap i _ (by omega),e]
    exact old

private theorem generate (t n : Nat) (ht : t<10) :
    Latched.pairs (line (t+1)) ((817:Nat).testBit t,(142:Nat).testBit t) n =
      (column n t,prior n t) := by
  induction n with
  | zero =>
    have e : ∀ d : Fin 10, (817:Nat).testBit d.val=column 0 d.val := by decide +kernel
    exact Prod.ext (e ⟨t,ht⟩) rfl
  | succ n ih =>
    rw [Latched.pairs,ih,equation n t ht]
    rfl

def base : Tape := place (fun i => column i 0) shoulder

private theorem matches_line (d : Nat) (h : d≤10) :
    code base (glide.drop d)=line d := by
  suffices ∀ j : Nat, ∀ i : Nat, i+j=10 → code base (glide.drop i)=line i from
    this (10-d) d (by omega)
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [show i=10 by omega,show glide.drop 10=[] by decide +kernel]
    rfl
  | succ j ih =>
    intro i hi
    have e : i<glide.length := by change i<10;omega
    have p := ih (i+1) (by omega)
    rw [List.drop_eq_getElem_cons e]
    funext n
    rw [code,p]
    have b : glide[i]=((817:Nat).testBit i,(142:Nat).testBit i) := by
      simp only [glide,words,List.getElem_ofFn]
    rw [b,generate _ _ (by omega),line,if_neg (by omega : ¬i=10)]

theorem periodic (i : Nat) (h : 105≤i) : column i 0=ether i := by
  have cert : ∀ j : Fin 14, column (105+j.val) 0=ether (105+j.val) := by decide +kernel
  let j := (i-105)%14
  have e := cert ⟨j,by unfold j;omega⟩
  have a : column i 0=column (105+j) 0 := by
    unfold column index
    rw [if_neg (by omega : ¬i<105),if_neg (by omega : ¬105+j<105)]
    rw [show (105+j-105)%14=(i-105)%14 by unfold j;omega]
  rw [a,e,ether,ether,show (105+j)%14=i%14 by unfold j;omega]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem absence : ∀ n : Fin 119, ∀ d : Fin 10, ¬∀ i : Fin 15,
    column (n.val+i.val) d.val=Latched.col i.val 0 := by decide +kernel

theorem distinct (n d : Nat) (hd : d<10) : ¬∀ i : Fin 15,
    column (n+i.val) d=Latched.col i.val 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<119
    · exact absence ⟨n,small⟩ ⟨d,hd⟩
    intro h
    apply ih (n-14) (by omega)
    intro i
    rw [←wrap (n-14+i.val) _ (by omega),show n-14+i.val+14=n+i.val by omega,h]

def Agree (u v : Tape) (n : Nat) := ∀ i : Nat, i<n → u i=v i

variable {u v : Tape} {k : Nat}

private theorem Agree.pairs (h : Agree u v k) (q : Bool×Bool) (i : Nat) (hi : i≤k) :
    Latched.pairs u q i=Latched.pairs v q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Latched.pairs,Latched.pairs,h _ (by omega),ih (by omega)]

theorem Agree.code_of (h : Agree u v k) (qs : Script) :
    Agree (code u qs) (code v qs) (k+qs.length) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    intro i hi
    rw [List.length_cons] at hi
    rw [code,code,ih.pairs _ _ (by omega)]

theorem Agree.place_of (h : Agree u v k) (bs : List Bool) :
    Agree (place u bs) (place v bs) (k+bs.length) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    rintro (_|i) hi
    · rfl
    rw [List.length_cons] at hi
    exact ih i (by omega)

private theorem feed (m : Nat) : Agree (rail destination m) base (16*m) := by
  induction m with
  | zero => intro i hi;omega
  | succ m ih =>
    have p := ih.code_of glide
    have e : code base glide=fun i => column i 0 := matches_line 0 (by decide)
    rw [e] at p
    rw [show 16*(m+1)=16*m+10+6 by omega]
    exact p.place_of shoulder

theorem wave (m d : Nat) (hd : d<10) :
    Agree (code (rail destination m) (glide.drop d))
      (fun i => column i d) (16*m+(10-d)) := by
  have e := (feed m).code_of (glide.drop d)
  rw [matches_line _ (by omega),line,if_neg (by omega : ¬d=10),
    List.length_drop,show glide.length=10 by rfl] at e
  exact e

end Rule30.FastReturn
