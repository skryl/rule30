import Rule30.WatchHeadCanalFrontierSync

/-! The inverse scan discards at most 147/17 moving rays per
step on average over every prefix, including the transient. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Ruler (frame)
open Watched.Control (Pair push)

def state : Nat → State
  | 0 => ⟨0,by decide⟩
  | s+1 => move (state s)
def cost (s : Nat) := (node (state s).val).span
def cut : Nat → Nat
  | 0 => 0
  | s+1 => cut s+cost s

theorem account (s : Nat) : (493*s+cut s)%533=(node (state s).val).key ∧
    17*cut s+(node (state s).val).credit=147*s := by
  induction s with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih =>
    have e := transitions (state s)
    dsimp only at e
    rw [cut,state,cost]
    constructor
    · rw [←e.1,←ih.1];omega
    have := e.2.1
    omega

theorem budget (s : Nat) : 17*cut s≤147*s :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (account s).2)

theorem reset (s : Nat) :
    resets ((493*s+cut s)%533) (cost s)=true := by
  rw [(account s).1]
  exact (transitions (state s)).2.2

theorem letter (s a k : Nat) : ground 0 ((493*s+a)%533+k)=ref s (a+k) := by
  rw [ref,←period,←period 0 (493*s+(a+k))]
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
