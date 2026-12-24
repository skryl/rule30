import Rule30.BobbinRelayRailTwentyThreeStrikeDial

/-! Cut the timer from a precomputed carrier independently of all three live inputs. The first failure of 46-tick repetition is at the exact chosen tick. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial
variable {k n t : Nat} {d : Data} {x y : Row}

/-- The clock law concerns ordinary physical cells, including all ticks between epochs. -/
structure Timed (n : Nat) (y : Row) : Prop where
  again : ∀s a b u, u+46 < width n →
    atPin (row n y s a b) (u+46) = atPin (row n y s a b) u
  hit : ∀s a b, atPin (row n y s a b) (width n) = !s

theorem original (d : Data) (t m : Nat) :
    atPin (idle d) (t+46*m) = atPin (idle d) t := by
  unfold atPin sample
  rw [idleEcho]

theorem before (q : Turn k d 0 t) (u : Nat) (l : u≤t) :
    atPin (active k d) u=atPin (idle d) u :=
  held fun v p => q.prior v (by omega)

theorem fromTurn (p : 0<n) (q : Turn k d 0 t) (e : width n≤t+1) :
    Timed n (crop (active k d) (t+1-width n)) := by
  have z : t+1-width n≤t := by unfold width;omega
  constructor
  · intro s a b u l
    rw [line _ _ _ _ _ _ _ (by omega),line _ _ _ _ _ _ _ (by omega),
      before q (t+1-width n+(u+46)) (by omega),before q (t+1-width n+u) (by omega),
      ←Nat.add_assoc,show atPin (idle d) (t+1-width n+u+46)=_ from original d (t+1-width n+u) 1]
  · intro s a b
    rw [line _ _ _ _ _ _ _ (Nat.le_refl _),Nat.sub_add_cancel e,before q _ z]
    have r := original d (t+1-width n) (2*n)
    rw [show 46*(2*n)=width n by unfold width;omega,Nat.sub_add_cancel e] at r
    have h : atPin (active k d) (t+1) = !atPin (idle d) (t+1) := q.written
    rw [h,r]
    exact (show ∀s x : Bool, (s ^^ (x ^^ !x)) = !s by decide) _ _

theorem supply (n : Nat) (p : 0<n) :
    ∃t, t≤Reset.limit (4*n) 0+1 ∧ Turn (4*n) (fun _ => false) 0 t ∧
      Timed n (crop (active (4*n) (fun _ => false)) (t+1-width n)) := by
  obtain ⟨t,l,u,q⟩ := turn (4*n) (fun _ => false) 0
  exact ⟨t,u,q,fromTurn p q (by unfold width;omega)⟩

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
