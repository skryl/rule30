import Rule30.ForwardLoomBraidBell110DockPeriod

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

/-- Undo the sender/receiver permutation after the physical read. -/
def previous : Map
  | .rise => .high
  | .middle => .rise
  | .low => .middle
  | .high => .low

def write (f : Feed) : Feed := fun k s => f k (previous s)
def latch : Feed := fun _ => previous
def pick (d : Bool) : Phase := if d then .high else .rise
def Touch (x : Row) :=
  LeftEq (view x (-9)) (Bell110.receive.load (carry previous (supply latch 0))) ∧
  Ready (view x (-9)) .low
def Raw (x : Row) (d : Bool) := Touch x ∧ x (-1)=d

variable {x : Row} {d : Bool}

theorem correct (s : Phase) : previous (lap s)=s := by cases s <;> rfl

theorem update (f : Feed) (s : Phase) (k : Nat) :
    state (write f) s (k+1)=f k (state (write f) s k) := by
  rw [state,write,correct]

theorem recurrent : Repeats latch 0 1 := ⟨by decide,fun _ _ => rfl⟩

theorem control : LeftEq (supply latch 0) (turn previous (supply latch 0)) := by
  have l := installed latch 0
  rw [recurrent.same] at l
  exact l

theorem arrive (h : Aligned x latch 0 (pick d)) : Raw (run x 17) d := by
  obtain ⟨m,n,r⟩ := Bell110.emit
    (y:=Bell110.receive.load (carry previous (supply latch 0))) (h.1.trans control) h.2
  have a : Bell110.stage (pick d)=.low := by cases d <;> rfl
  rw [a] at n
  refine ⟨⟨m,n⟩,?_⟩
  change Bell110.mid x 8=d
  cases d
  · exact r.2 rfl
  exact r.1 rfl

theorem Touch.set (h : Touch x) (v : Bool) : Raw (edit x (-1) v) v := by
  refine ⟨⟨?_,?_⟩,by simp [edit]⟩
  · intro i g
    rw [view,edit,if_neg (by omega)]
    exact h.1 i g
  intro i g
  rw [view,edit,if_neg (by omega)]
  exact h.2 i g

theorem Raw.restored (h : Raw x d) : Aligned (run x 69919) latch 0 (pick d) := by
  obtain ⟨l,t⟩ := Bell110.act (y:=carry previous (supply latch 0)) h.1.1 h.1.2
  have w : (view x (-9)) 8=d := h.2
  have v : Pulse110.step d Phase.low.data=(lap (pick d)).data := by cases d <;> rfl
  rw [w,v] at t
  have z := carried (f:=previous) (y:=supply latch 0) (s:=lap (pick d)) l t
  have e : landed (Bell110.finish (view x (-9)))=run x 69919 := by
    funext i
    rw [landed,Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [correct,e] at z
  exact z

theorem Raw.next (h : Raw x d) : Raw (run x period) d := by
  have a := arrive h.restored
  rwa [←run_add] at a

theorem Raw.forever (h : Raw x d) (k : Nat) : Raw (run x (period*k)) d := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next

end Rule30.ForwardLoom.Braid.Bell110Dock
