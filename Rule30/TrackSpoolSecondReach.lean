import Rule30.TrackSpoolSecondRail

/-! The transient provides at most eight middle marks. If the
second cold cannot occur in this position, the incoming one-cold
state gives arbitrarily many such marks. If the first cold cannot
occur, the outgoing one-cold state does the same. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

inductive Reach where
  | transient | before | after
  deriving Repr, DecidableEq

namespace Reach

def Works (n : Nat) (u : Count) (b : Bool) : Reach → Prop
  | transient => n≤8
  | before => u≠.one ∨ b=true
  | after => u≠.none ∨ b=true

def address (z : Int) (r i j : Nat) (v : Rail) : Reach → Int
  | transient => v.site z r i j
  | before => if v=.middle then z-↑(20*i+6:Nat) else v.site z r i j
  | after => if v=.middle then post z r-↑(20*i+6:Nat) else v.site z r i j

variable {x : Row} {z : Int} {s r n i j : Nat} {u : Count} {b : Bool} {bs : Word} {w : Reach}

theorem middle (u : Count) : (panel u)[6]?=some (decide (u=.one)) := by
  cases u <;> decide +kernel

theorem raw (h : Live x s z u r (b::bs)) (v : Rail) (t : w.Works n u b)
    (l : 5*i+j<r) (a : v=.middle → i<n) :
    Cross.raw x s (w.address z r i j v)=v.bit u b := by
  cases w
  · exact rails h v l (fun eq => Nat.lt_of_lt_of_le (a eq) t)
  · rw [address]
    split
    · rename_i f
      subst v
      have p := stripe (parts h).1 (show i<r by omega) (show 6<20 by decide)
      rw [middle] at p
      rw [←Option.some.inj p]
      cases u <;> cases b <;> first | rfl | simp [Works] at t
    exact rails h v l (fun e => by contradiction)
  rw [address]
  split
  · rename_i f
    subst v
    have p := stripe (parts h).2.2 (show i<r by omega) (show 6<20 by decide)
    rw [middle] at p
    rw [←Option.some.inj p]
    cases u <;> cases b <;> first | rfl | simp [Works] at t
  exact rails h v l (fun e => by contradiction)

end Reach
end Rule30.TrackSpool.Second
