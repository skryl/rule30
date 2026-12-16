import Rule30.HiddenTileHollyNineDetector

/-! One periodic program separates an indefinitely running input
from all eight finite countdowns. Every tick at site -869 agrees
with the running oscillator except the prescribed missing highs. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Countdown

def code (d : Phase) : Phase := [4,2,6,5,7,3,1,0,8][d.val]!
def left (d : Phase) (n : Nat) : Phase :=
  if d=8 then 8 else ⟨d.val-n,by omega⟩
def loop : Feed := fun k => opcode [5,4,6,4,1][k%5]!
def live (x : Row) (d : Phase) := Aligned x loop 0 (code d)
def alarm (d : Phase) (t : Nat) := ∃n : Nat,d≠8 ∧ d.val≤n ∧ t=61435*n+952
def missing (d : Phase) (t : Nat) := ∃n : Nat,d≠8 ∧ d.val≤n ∧ t=61435*n+1438

set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

theorem repeats : Repeats loop 0 5 := by
  refine ⟨by decide,fun i _ => ?_⟩
  rw [loop,loop,Nat.add_mod_right]

theorem given : ∃e : Encoding,∀d,live (e.row (List.replicate (code d).val false)) d := by
  obtain ⟨a,p,l,_,h⟩ := recurring repeats
  refine ⟨install loop a p l,fun d => ?_⟩
  have g := h (List.replicate (code d).val false)
  rwa [reads] at g

theorem runBlock (n : Nat) (d : Phase) :
    state loop (5*n) (code d) 5=code (left d 1) := by
  have e (k : Nat) : loop (5*n+k)=loop k := by
    rw [loop,loop,Nat.add_comm,Nat.add_mul_mod_self_left]
  rw [state,state,state,state,state,state,e,e,e,e,e]
  decide +revert +kernel

variable {x v : Row} {d : Phase}

theorem zero (d : Phase) : left d 0=d := by decide +revert +kernel

theorem decrement (d : Phase) (n : Nat) : left (left d n) 1=left d (n+1) := by
  unfold left
  by_cases z : d=8
  · simp [z]
  rw [if_neg z,if_neg z]
  have h : d.val≠8 := fun p => z (Fin.ext p)
  rw [if_neg]
  · apply Fin.ext;dsimp;omega
  intro q
  have e := congrArg Fin.val q
  change d.val-n=8 at e
  omega

theorem labels (d : Phase) (n : Nat) : state loop 0 (code d) (5*n)=code (left d n) := by
  induction n with
  | zero => rw [zero];rfl
  | succ n ih =>
    rw [Nat.mul_succ,state,state,state,state,state,ih]
    have h := runBlock n (left d n)
    rw [state,state,state,state,state,state,decrement] at h
    simp only [Nat.zero_add,Nat.add_zero] at h ⊢
    exact h

theorem awake (d : Phase) (k : Nat) :
    active (loop k) (state loop 0 (code d) k) ↔
      ∃n : Nat,k=5*n ∧ d≠8 ∧ d.val≤n := by
  by_cases g : k%5=0
  · let n := k/5
    have e : k=5*n := by unfold n;omega
    rw [e,show loop (5*n)=opcode 5 by rw [←e,loop,g];rfl,labels,mark]
    rw [show ∀a,code a=4 ↔ a=0 by decide,left]
    constructor
    · intro h
      refine ⟨n,rfl,?_,?_⟩
      · intro u;rw [if_pos u] at h;contradiction
      split at h
      · contradiction
      have u := congrArg Fin.val h
      change d.val-n=0 at u
      omega
    rintro ⟨m,l,h,u⟩
    rw [if_neg h]
    apply Fin.ext
    change d.val-n=0
    omega
  have p : ∀j : Fin 5,j.val≠0 → cost (loop j.val).pre<5 := by decide
  have q := p ⟨k%5,by omega⟩ g
  simp only [loop,Nat.mod_mod] at q
  constructor
  · intro h
    have u := h.1
    rw [loop] at u
    omega
  rintro ⟨n,e,_⟩
  omega

theorem live.detection (g : live x d) (t : Nat) :
    (found x t ↔ alarm d t) ∧ (detector.fires (run x t) ↔ alarm d t) := by
  unfold live at g
  rw [g.decode,g.detect,and_self]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨n,rfl,l,u⟩ := (awake _ _).mp a
    exact ⟨n,l,u,by unfold anchor period;omega⟩
  rintro ⟨n,l,u,rfl⟩
  exact ⟨5*n,by unfold anchor period;omega,(awake _ _).mpr ⟨n,rfl,l,u⟩⟩

theorem live.oscillates (h : live v 8) (t : Nat) :
    run v (61435+t) sensor=run v t sensor := by
  unfold live at h
  have a := h.after 5
  have q := labels 8 1
  have e : supply loop 5=supply loop 0 := repeats.same
  change Aligned (run v 61435) loop 5 (state loop 0 (code 8) (5*1)) at a
  rw [q,show left 8 1=8 by decide,Aligned,e] at a
  have b : Aligned (run v 61435) loop 0 (code 8) := a
  rw [run_add]
  exact b.trace h t fun _ _ => Iff.rfl

theorem live.loss (g : live x d) (h : live v 8) (t : Nat) :
    run x t sensor≠run v t sensor ↔ missing d t := by
  unfold live at g h
  constructor
  · intro a
    apply Classical.byContradiction
    intro b
    apply a
    apply g.trace h
    intro k e
    rw [awake,awake]
    constructor
    · rintro ⟨n,rfl,l,u⟩
      exact False.elim (b ⟨n,l,u,by unfold period at e;omega⟩)
    rintro ⟨_,_,l,_⟩
    contradiction
  rintro ⟨n,l,u,rfl⟩
  have a := (awake d (5*n)).mpr ⟨n,rfl,l,u⟩
  have b : ¬active (loop (5*n)) (state loop 0 (code 8) (5*n)) := by
    rw [awake]
    rintro ⟨_,_,z,_⟩
    contradiction
  rw [show 61435*n+1438=anchor (5*n)+486 by unfold anchor period;omega,
    g.hears _ _ (by decide),h.hears _ _ (by decide),heard,if_pos ⟨a,rfl⟩,heard,
    if_neg (fun w => b w.1),a.1]
  decide

theorem live.levels (g : live x d) (n : Nat) :
    run x (61435*n+1438) sensor=decide (d=8 ∨ n<d.val) := by
  unfold live at g
  have e : cost (loop (5*n)).pre=5 := by
    rw [loop,show 5*n%5=0 by omega];rfl
  rw [show 61435*n+1438=anchor (5*n)+486 by unfold anchor period;omega,
    g.hears _ _ (by decide),heard,e]
  split
  · rename_i a
    obtain ⟨m,w,l,u⟩ := (awake _ _).mp a.1
    rw [decide_eq_false (fun q => q.elim l (by omega) : ¬(d=8 ∨ n<d.val))]
  rename_i a
  rw [decide_eq_true (show d=8 ∨ n<d.val by
    apply Decidable.byContradiction
    intro h
    exact a ⟨(awake _ _).mpr ⟨n,rfl,(fun p => h (Or.inl p)),(Nat.le_of_not_lt fun p => h (Or.inr p))⟩,rfl⟩)]
  decide

theorem live.first (g : live x d) (h : live v 8) (l : d≠8) :
    (∀t,t<61435*d.val+1438 → run x t sensor=run v t sensor) ∧
    run x (61435*d.val+1438) sensor=false ∧ run v (61435*d.val+1438) sensor=true := by
  refine ⟨?_,?_,?_⟩
  · intro t e
    apply Decidable.byContradiction
    intro q
    obtain ⟨n,_,u,w⟩ := (g.loss h t).mp q
    omega
  · rw [g.levels,decide_eq_false (fun q => q.elim l (Nat.lt_irrefl _) : ¬(d=8 ∨ d.val<d.val))]
  rw [h.levels,decide_eq_true (Or.inl rfl : (8:Phase)=8 ∨ d.val<(8:Phase).val)]

end Rule30.HiddenTile.Holly.Home.Nine.Countdown
