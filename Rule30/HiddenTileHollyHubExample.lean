import Rule30.HiddenTileHollyHubTag

/-! A single fixed program has infinite and finite runs. Every
third turn of the infinite one regenerates a one. Removing any
such one makes every later turn empty. -/
namespace Rule30.HiddenTile.Holly.Home.Hub

def relay : CTS.Program := ⟨3,by decide,fun j => if j.val=1 then [] else [false,false,true]⟩
def running (k : Nat) : Value := if k%3=0 then 0 else if k%3=1 then 5 else 6
def stopped (k : Nat) : Value := if k=0 then 6 else if k=1 then 0 else 4

theorem relaySmall : Small relay := by
  intro k
  unfold short Ivy.Fifo.table
  simp only [relay]
  split <;> simp

theorem relayOp (k : Nat) :
    control relay k=if k%3=1 then ⟨false,false⟩ else ⟨true,false⟩ := by
  change tagOp (if k%3=1 then [] else [false,false,true])=_
  split <;> rfl

theorem runningState (k : Nat) : state (maps (control relay)) 0 0 k=running k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih,maps,Nat.zero_add,relayOp,running,running]
    repeat' split
    all_goals first | omega | rfl

theorem stoppedState (k : Nat) : state (maps (control relay)) 0 6 k=stopped k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih,maps,Nat.zero_add,relayOp,stopped,stopped]
    repeat' split
    all_goals first | omega | rfl

theorem running.ne (k : Nat) : running k≠4 := by
  unfold running
  repeat' split
  all_goals decide

variable {x y : Row}

theorem silent (g : Loaded x relay [true]) (t : Nat) :
    run x (t+208611) sensor=run x t sensor ∧ ¬found x t ∧ ¬detector.fires (run x t) := by
  change Ready x (control relay) 0 0 at g
  have a (k : Nat) : state (maps (control relay)) 0 0 k≠4 :=
    by rw [runningState];exact running.ne _
  refine ⟨g.forever (cyclic relay) a t,?_⟩
  simp [g.vertical,g.spatial,a]

theorem stop (g : Loaded y relay [false,true]) (t : Nat) :
    (found y t ↔ ∃k,t=anchor k ∧ 2≤k) ∧
    (detector.fires (run y t) ↔ ∃k,t=anchor k ∧ 2≤k) := by
  change Ready y (control relay) 0 6 at g
  have a (k : Nat) : stopped k=4 ↔ 2≤k := by
    unfold stopped
    repeat' split
    all_goals simp <;> omega
  simp only [g.vertical,g.spatial,stoppedState,a,iff_self,and_self]

theorem firstMiss (g : Loaded x relay [true]) (h : Loaded y relay [false,true]) (t : Nat) :
    run x t sensor≠run y t sensor ↔ t%period=1291 ∧ 140365≤t := by
  change Ready x (control relay) 0 0 at g
  change Ready y (control relay) 0 6 at h
  rw [g.compare h,runningState,stoppedState,decide_eq_true (running.ne _)]
  unfold period stopped
  repeat' split
  all_goals simp <;> omega

theorem regenerates (g : Loaded x relay [true]) (k : Nat) :
    pin x (3*k)=true ∧ head x (3*k+3)=true := by
  change Ready x (control relay) 0 0 at g
  rw [(g.three (3*k)).1,g.arrival,Nat.zero_add,relayOp,runningState,running,
    show 3*k%3=0 by omega]
  decide

theorem lost (g : Loaded x relay [true]) (k : Nat) (t : Nat) :
    let z := run (change x (3*k) false) 7306
    run z (mark t) sensor=false ∧ (found z t ↔ ∃j,t=anchor j) ∧
      (detector.fires (run z t) ↔ ∃j,t=anchor j) := by
  change Ready x (control relay) 0 0 at g
  have a := g.write (3*k) false
  rw [runningState,running,show 3*k%3=0 by omega] at a
  change Ready _ _ _ 4 at a
  have e (j : Nat) : state (maps (control relay)) (0+3*k+1) 4 j=4 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [state,ih,maps,relayOp];split <;> rfl
  simp only [a.pulse,a.vertical,a.spatial,e,and_true,iff_self,and_self]
  decide

end Rule30.HiddenTile.Holly.Home.Hub
