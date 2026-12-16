import Rule30.ForwardLoomCycleLiveCode

/-! On the common periodic supply an ordinary 0001 reappears
every eighteen ticks, with both alarms quiet in between. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam
open Watched.Control (build)

def state (x : Nat) := build supply x

theorem revisit (x : Nat) : state x=Recall.line Cycle.hold supply x := by
  rw [Recall.line,restart];rfl

variable {p : Bool} {x : Nat} (h : low (home p) x)
include h

theorem circulates (k : Nat) :
    ∃y,low (home p) y ∧ Route (state x) (9*k) (state y) := by
  induction k with
  | zero => exact ⟨x,h,Route.refl _⟩
  | succ k ih =>
    obtain ⟨y,g,t⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨_,(remember p g).2,t.join ?_⟩
    rw [revisit y]
    exact Walk.motion (remember p) (rhythmReturn _) rfl g supply

theorem step (k : Nat) : Tour (run (state x) (18*k)) p := by
  obtain ⟨y,g,e⟩ := circulates h k
  rw [show 18*k=2*(9*k) by omega,e.eq,revisit]
  exact tour g false supply

theorem silent : Cycle.Safe (state x) := by
  constructor
  · rintro ⟨j,a⟩
    obtain ⟨_,_,e⟩ := circulates h (j+1)
    exact e.clear.silent j (by omega) a
  intro j
  obtain ⟨_,_,e⟩ := circulates h (j+1)
  exact e.beats.high j (by omega)

omit h in
theorem issuedAt {x : Nat} (g : low (home false) x) (k : Nat) :
    let Y := run (state x) (18*k+14)
    returned Y=loop ∧ output Y=loop ∧ Y 4=false := by
  obtain ⟨y,l,t⟩ := circulates g k
  dsimp only
  rw [run_add,show 18*k=2*(9*k) by omega,t.eq,revisit,hold,returnPath,combine]
  have r := reach false l
  rw [show 14=(hide++narrow++openUp).length from rfl,(r.1.done _).eq]
  have m := returnValue r.2 (Recall.pre (returnTo false) supply)
  simp only [east,List.cons.injEq,and_true] at m
  rw [returned,output,returned,m.1,m.2.1,m.2.2.1,m.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Cycle.Live
