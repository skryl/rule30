import Rule30.TagRelayHeadStreamEdit

/-! The physical assignment at the current contact can replace one
initial admission or cancel one recurring 001. No new initialization
or change to the underlying script is needed. -/
namespace Rule30.TagRelay.Head.Stream
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix.Station (deck)
open Ivy.Fifo (Word)

variable {x : Row} {a b c : Bool} {ds : Word} {i : Value} {j k : Nat}

private theorem renewed (ds : Word) (i : Value) (q : Fin 3) (v : Bool) :
    mem ds (renew i q v) (q.val+1)=Hub.shift (mem ds i q.val) v := by
  rw [mem.step,boot ds q.isLt]
  have r : q=0 ∨ q=1 ∨ q=2 := (by decide : ∀w : Fin 3,w=0 ∨ w=1 ∨ w=2) _
  rw [←pack i]
  rcases r with rfl|rfl|rfl
  · change Toggle.next Hub.first (renew (triple (Hub.first i) (Hub.second i) (Hub.third i)) 0 v)=
      Hub.shift (triple (Hub.first i) (Hub.second i) (Hub.third i)) v
    revert i v;decide +kernel
  · change Toggle.next Hub.first (mem ds (renew _ 1 v) 1)=Hub.shift (mem ds (triple _ _ _) 1) v
    rw [renew,mem.one,mem.one]
    revert i v;decide +kernel
  change Toggle.next Hub.first (mem ds (renew _ 2 v) 2)=Hub.shift (mem ds (triple _ _ _) 2) v
  rw [renew,mem.two,mem.two]
  revert i v;decide +kernel

theorem change (g : Radix.Station.Ready x (control ds) 0 i) (q : Fin 3) (v : Bool) :
    Joined x ds i (renew i q v) q.val v := by
  refine ⟨g,?_⟩
  have b := get (atTurn g q.val)
  rw [boot ds q.isLt] at b
  rw [renewed,Stock.latch,run_add]
  exact Toggle.Round.write (i:=mem ds i q.val) (o:=Hub.first)
    (y:=deck (control ds) (q.val+1)) b v

theorem Loaded.replaced (g : Loaded x a b c ds) (h : older ds)
    (q : Fin 3) (v : Bool) (t : Nat) :
    let i := renew (triple a b c) q v
    (alarm.fires (edited x q.val v t) ↔ hit (Hub.first i) (Hub.second i) (Hub.third i) ds t) ∧
    (observed x q.val v t ↔ alarm.fires (edited x q.val v t)) := by
  have e := change g q v
  rw [e.temporal,e.spatial,and_iff_left Iff.rfl]
  apply exists_congr
  intro m
  by_cases u : scheduled ds m
  · have ge := onSchedule u
    let i := renew (triple a b c) q v
    have r := mem.zero ds (Hub.first i) (Hub.second i) (Hub.third i) m
    rw [pack] at r
    rw [poked.after _ _ _ (by unfold startOf at ge;omega),r,empty _ _ _ h]
    simp [Nat.not_lt_of_ge ge,i]
  simp [u]

theorem Loaded.quench (g : Loaded x a b c ds) (u : live a b c=true) (j : Nat) :
    Joined x ds (triple a b c) 4 (againAt ds j) false := by
  refine ⟨g,?_⟩
  have z := get (atTurn g (againAt ds j))
  have e : mem ds (triple a b c) (againAt ds j)=0 := by
    rw [againAt,mem.released,(again _ _ _ u _).1]
  rw [e,againAt,Head.suffix] at z
  have r := force (f:=active (mode (8+3*j))) (i:=0)
    (y:=deck (control ds) (againAt ds j+1)) z false
  have w : (active (mode (8+3*j))).next (replaceFirst 0 false)=4 := by
    change advance _ _=4
    rw [canonical _ (by omega),(again _ _ _ u _).2]
    rfl
  rw [w] at r
  rw [mem.empty,Stock.latch,run_add]
  exact r

theorem Loaded.feedback (g : Loaded x a b c ds) (h : older ds)
    (u : live a b c=true) (j t : Nat) :
    let k := againAt ds j
    Stock.pin x k=true ∧ source a b c ds k=[true] ∧ source a b c ds (k+1)=[false,false,true] ∧
    ¬alarm.fires (run x t) ∧
    (alarm.fires (edited x k false t) ↔ ∃m,k<m ∧ t=anchor m ∧ scheduled ds m) ∧
    (observed x k false t ↔ alarm.fires (edited x k false t)) ∧
    ∀m,k<m → edited x k false (period*m+66987) 1184=false := by
  obtain ⟨v,w⟩ := again a b c u j
  have orig : source a b c ds (againAt ds j)=[true] := by
    rw [againAt,←queue _ _ _ h,v,book,if_neg (by omega)]
    rfl
  have f := g.quench u j
  have e := mem.live ds u
  refine ⟨(g.pin h _).trans (by rw [orig];rfl),orig,?_,?_,?_,?_,?_⟩
  · rw [source.step,orig,againAt,issuedRule h,w]
    rfl
  · intro r
    obtain ⟨m,_,z⟩ := (Radix.Station.Ready.spatial g _).mp (Scope.short r)
    rw [equiv] at z
    exact e _ z
  · rw [f.spatial]
    apply exists_congr
    intro m
    by_cases l : againAt ds j<m
    · simp [l,poked.after _ _ _ l,mem.empty]
    have a : poked ds (triple a b c) 4 (againAt ds j) m=mem ds (triple a b c) m :=
      Stock.splice.old _ _ _ _ _ (by omega)
    simp [l,a,e m]
  · rw [f.temporal,f.spatial]
  intro m l
  rw [f.future l,mem.empty,read,if_neg (by unfold againAt at l;omega)]
  rfl

end Rule30.TagRelay.Head.Stream
