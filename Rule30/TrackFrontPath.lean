import Rule30.TrackFrontStep

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Once committed, no eastern continuation can undo the
alarm. Until then the front stays within its safety margin. -/

def mark (x : Row) (q a : Int) : Int := ↑(rate x a (q+a))
def Bounds (a b r s t : Int) :=
  (s<16 → r<16 ∧ a+r≤b+s) ∧ (16≤r → 16≤s ∧ 2*(b-a)+t≤s-r)

variable {x : Row} {q a b : Int}

theorem range (h : Spot x q a) :
    (0≤mark x q a ∧ mark x q a≤13) ∨ (16≤mark x q a ∧ mark x q a≤31) := by
  have := (test h).1
  unfold mark
  omega

theorem once (h : Spot x q a) (g : Spot (step x) (q+39) b) :
    Bounds a b (mark x q a) (mark (step x) (q+39) b) 1 := by
  unfold Spot at h g
  rw [show q+39+b=q+a+39+(b-a) by omega] at g
  have l := h.lower g
  have k := allowed h g
  unfold Bounds mark
  rw [show q+39+b=q+a+39+(b-a) by omega]
  unfold Allow at k
  split at k <;> omega

theorem Bounds.join {c r s v t : Int} (h : Bounds a b r s t) (g : Bounds b c s v 1) :
    Bounds a c r v (t+1) := by unfold Bounds at *;omega

theorem walk (h : Spot x q a) (t : Nat) :
    ∃ b,Spot (run x t) (q+39*↑t) b ∧
      Bounds a b (mark x q a) (mark (run x t) (q+39*↑t) b) t := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact ⟨a,h,by unfold Bounds;omega⟩
  | succ t ih =>
    obtain ⟨b,g,s⟩ := ih
    obtain ⟨c,w⟩ := g.next
    rw [run,Int.natCast_succ,show q+39*(↑t+1)=q+39*↑t+39 by omega]
    exact ⟨c,w,s.join (once g w)⟩

theorem irrevocable (h : Spot x q a) (l : 16≤mark x q a) (t : Nat) :
    ∃b,Spot (run x t) (q+39*↑t) b ∧ 16≤mark (run x t) (q+39*↑t) b ∧
       ↑t≤2*(a-b)+15 := by
  obtain ⟨b,g,w⟩ := walk h t
  have i := range g
  have u := w.2 l
  exact ⟨b,g,u.1,by omega⟩

end Rule30.TrackFront
