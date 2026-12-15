import Rule30.TransitStrideDepth
import Rule30.TransitStrideAlarm
import Rule30.TransitFilmMiddleCheck

/-!
Concrete indistinguishable pairs on the prescribed path. The movie
width is unbounded. The two tests may separately retain the clock
phase and depth of every distinct movie.
-/
namespace Rule30.Transit.Stride
open Rotor.Front.Pair.Compass
open ForwardSlice (lag)
open Plan.Packed (ones)
open Packet (Has evolve)
open Ruler (frame)

private theorem pulse {x : Row} {L h p : Nat}
    (e : ∀ j, x j=decide (0≤j ∧ j<(h:Int)))
    (c : evolve (ones h <<< L) p=ones h <<< L) :
    Repeat x p (-↑L) := by
  have v (n : Nat) : Has x (-↑L) n (ones h <<< L) := by
    intro j _
    rw [Nat.testBit_shiftLeft,Plan.Packed.ones_bit,e,
      Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  intro j l
  let i := (j+L).toNat
  have r := (v _).after (m:=i+1) p (Nat.le_refl _) i (by omega)
  rw [c,v (i+1) _ (by omega),show -(L:Int)+↑i=j by unfold i;omega,
    show -(L:Int)+p+↑i=j+p by unfold i;omega] at r
  exact r.symm

theorem Binary.witness :
    Empties Queue.repeatOne [false] ∧ ¬Empties Queue.repeatOne [true] ∧
    views lag 3 4 9 ((Queue.code Queue.repeatOne).row [false])=
      views lag 3 4 9 ((Queue.code Queue.repeatOne).row [true]) := by
  refine ⟨⟨1,rfl⟩,Queue.diverges,?_⟩
  have e (j : Int) : Queue.Alarm.seed j=decide (0≤j ∧ j<↑(4:Nat)) := by
    rw [Queue.Alarm.seed_bit,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega
  have r := pulse (L:=11) (p:=128) e (by decide +kernel)
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared,
    Queue.Alarm.stamped,Queue.Alarm.stamped]
  exact sameSets (k:=7) r (by decide) (by decide) (by decide) (by decide)

private theorem pilot : Repeat HeadPilot.seed 832 (-14) := by
  have b := pulse (L:=14) (p:=64) (h:=2) (x:=Film.Hex.two) (fun _ => rfl)
    (by decide +kernel)
  have d : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  intro j l
  by_cases a : 0≤j
  · exact d.multiple 32 j a
  have f : j≤0 := by omega
  have g := Film.Hex.replace 0 j f
  have u := HeadPilot.lower 0 j f
  rw [Ruler.origin,Ruler.origin] at g u
  rw [HeadPilot.lower _ _ f,←Film.Hex.replace _ _ f,(b.multiple 13) j l,g,u]

theorem Hex.witness :
    Drift.Hex.reports [true,false] ∧ ¬Drift.Hex.reports [true] ∧
    views lag 0 13 6 (Ring.code.row [true,false])=
      views lag 0 13 6 (Ring.code.row [true]) := by
  refine ⟨⟨2,⟨rfl,rfl⟩⟩,Drift.Hex.one,?_⟩
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live]
  exact sameSets (k:=10) pilot (by decide) (by decide) (by decide) (by decide)

end Rule30.Transit.Stride
