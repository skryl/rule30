import Rule30.TrackSpoolBellFixed
import Rule30.TrackSpoolFiveFourthRead
import Rule30.TrackSpoolSkeletonRun

/-!
The cold population for sound detection grows without bound. Tape
observations through the fourth dependent sweep have a narrower
proved domain. All formulas below apply to the same placement.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {bs : Word} {d i : Nat}

theorem many (n : Nat) (ne : bs≠[]) (h : bs.count false≤2^(2*d)) :
    let x := (waitFor d n).row bs
    (Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings x) ∧
    (Halts CTS.next CTS.halted (Depth.source d bs) ↔ Clear.detector.eventually x) := by
  dsimp only
  have a : 0<Depth.radius d := by have := Depth.tall d;omega
  rw [seed,Skeleton.halts ne h,alarm ne a (by unfold base;omega),fixed ne a (by unfold base;omega)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem anySize (n : Nat) (ne : bs≠[]) (h : bs.length≤2^(2*d)) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings ((waitFor d n).row bs) :=
  (many n ne (Nat.le_trans (List.count_le_length) h)).1

def fourth (x : Row) (d m i : Nat) :=
  let r := Depth.radius d
  Five.Fourth.decode x (west r 7 m) r d (base r m) m i

theorem four (ne : bs≠[]) (l : bs.count false≤4) (k : 0<d) :
    let x := (waitFor d 7).row bs
    (∀ i≤2*d+11,fourth (run x (date d bs.length i)) d bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i)) ∧
    (∀ t≤date d bs.length (2*d+11),¬low x t) ∧
    (Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings x) := by
  refine ⟨?_,noSignal d 7 bs,decision 7 ⟨ne,Or.inr ⟨k,l⟩⟩⟩
  intro i h
  rw [seed]
  exact Five.Fourth.all (e:=base (Depth.radius d) bs.length)
    (west (Depth.radius d) 7 bs.length) ne l k (Nat.le_refl _) (by unfold base;omega) h

end Rule30.TrackSpool.Bell
