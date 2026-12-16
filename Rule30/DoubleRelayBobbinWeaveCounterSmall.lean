import Rule30.DoubleRelayBobbinWeaveCounterSymbols

/-! Only three of the four pairs of endpoint flags and 26 of the
80 combinations of phase, split bits and comparison bits are needed.
These codes are independent of the program. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
set_option Elab.async false
set_option maxHeartbeats 3000000

def valid (p : Bool × Bool) := !(p.1 && p.2)
def tri (p : Bool × Bool) : Fin 3 := if p.1 then 1 else if p.2 then 2 else 0
def pair (k : Fin 3) := (decide (k.val=1),decide (k.val=2))

theorem pair_tri (a b : Bool) (h : valid (a,b)=true) : pair (tri (a,b))=(a,b) := by
  decide +revert

theorem tri_pair (k : Fin 3) : tri (pair k)=k := by decide +revert
theorem valid_pair (k : Fin 3) : valid (pair k)=true := by decide +revert

structure Data where
  p : Phase
  a : Bool
  d : Bool
  u : Index.DFA
deriving DecidableEq

def Good (z : Data) := valid z.u &&
  match z.p with
  | .start | .check => z.a && !z.d && decide (z.u=Index.init)
  | .split => !z.d
  | .feed | .finish => valid (z.a,z.d)

def rank (z : Data) : Fin 26 :=
  let j := (tri z.u).val
  let d := (tri (z.a,z.d)).val
  have u : j<3 := (tri z.u).isLt
  have v : d<3 := (tri (z.a,z.d)).isLt
  match z.p with
  | .start => 0
  | .check => 1
  | .split => ⟨2+2*j+z.a.toNat,by cases z.a <;> simp <;> omega⟩
  | .feed => ⟨8+3*j+d,by omega⟩
  | .finish => ⟨17+3*j+d,by omega⟩

def item (k : Fin 26) : Data :=
  if k.val=0 then ⟨.start,true,false,Index.init⟩
  else if k.val=1 then ⟨.check,true,false,Index.init⟩
  else if h : k.val<8 then
    ⟨.split,decide (k.val%2=1),false,pair ⟨(k.val-2)/2,by omega⟩⟩
  else
    let v := (k.val-8)%9
    let z := pair ⟨v%3,by omega⟩
    ⟨if k.val<17 then .feed else .finish,z.1,z.2,pair ⟨v/3,by unfold v;omega⟩⟩

theorem rank_item (k : Fin 26) : rank (item k)=k := by decide +revert +kernel

theorem good_item (k : Fin 26) : Good (item k)=true := by decide +revert +kernel

theorem item_rank (z : Data) (a : Good z=true) : item (rank z)=z := by
  rcases z with ⟨p,b,d,t,u⟩
  cases p <;> decide +revert +kernel

variable {Q : Type}

structure Letter (Q : Type) where
  pc : Q
  x : Bool
  y : Bool
  place : Fin 3
  aux : Fin 26
deriving DecidableEq

def data (s : Cell Q) : Data := ⟨s.phase,s.active,s.digit,s.test⟩
def Legal (s : Cell Q) := valid (s.first,s.middle)=true ∧ Good (data s)=true
def shrink (s : Cell Q) : Letter Q :=
  ⟨s.pc,s.x,s.y,tri (s.first,s.middle),rank (data s)⟩
def expand (v : Letter Q) : Cell Q :=
  let z := item v.aux
  let p := pair v.place
  ⟨v.pc,z.p,v.x,v.y,p.1,p.2,z.a,z.d,z.u⟩

theorem legal (v : Letter Q) : Legal (expand v) :=
  ⟨valid_pair v.place,good_item v.aux⟩

theorem shrink_expand (v : Letter Q) : shrink (expand v)=v := by
  change (⟨v.pc,v.x,v.y,tri (pair v.place),rank (item v.aux)⟩ : Letter Q)=v
  rw [tri_pair,rank_item]

theorem expand_shrink (s : Cell Q) (h : Legal s) : expand (shrink s)=s := by
  simp only [shrink,expand,pair_tri _ _ h.1,item_rank _ h.2]
  rfl

theorem cmp (t : Index.DFA) (h : valid t=true) (b c : Bool) :
    valid (Index.feed t b c)=true := by
  rcases t with ⟨d,e⟩
  decide +revert

private theorem fresh_ok (q : Q) (x y a b : Bool) (h : valid (a,b)=true) :
    Legal (fresh q x y a b) := ⟨h,rfl⟩

theorem origin_ok (s : Two.Config Q) (k i : Nat) : Legal (origin s k i) := by
  apply fresh_ok
  have u : 0<2^k := Nat.two_pow_pos k
  simp [valid];omega

theorem output_ok (p : Program Q) (s t : Cell Q) (b : Bool)
    (h : Legal s) (g : t∈output p b s) : Legal t := by
  obtain ⟨v,u⟩ := h
  have w : valid s.test=true := by unfold Good at u;rw [Bool.and_eq_true] at u;exact u.1
  unfold output at g
  cases e : s.phase <;> simp only [e] at g
  · by_cases a : stopping p s.pc=true
    · simp [a] at g
    simp [a,double] at g
    rcases g with rfl|rfl
    · exact ⟨v,by simpa [Good,data,e] using u⟩
    exact ⟨rfl,rfl⟩
  · obtain rfl := List.mem_singleton.mp g
    unfold check
    split
    · exact ⟨v,by simpa [Good,data,e] using u⟩
    exact ⟨v,by simp [Good,data,w];simp [data,Good,e] at u;exact u.2.1.2⟩
  · obtain rfl := List.mem_singleton.mp g
    exact ⟨v,by cases b <;> simp [scatter,data,Good,w] <;> simp [valid]⟩
  · obtain rfl := List.mem_singleton.mp g
    have t : valid (s.active,s.digit)=true := by
      simpa [data,Good,e,w] using u
    refine ⟨v,?_⟩
    simp only [data,feed,Good]
    split <;> rw [cmp _ w,t] <;> rfl
  · obtain rfl := List.mem_singleton.mp g
    unfold finish
    split
    · split <;> exact fresh_ok _ _ _ _ _ v
    exact ⟨v,by simp [data,Good,w]⟩

end Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
