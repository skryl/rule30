import Rule30.ForwardLoomSpurSweep
import Rule30.FlareTrackBeat

/-! On every legal power-of-two stride, count through the even
selection sweeps and test on the first high of the odd sweep. -/
namespace Rule30.ForwardLoom.Spur
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Weave
open DoubleRelay.Bobbin.Track (machine)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev stage (P w : Word) := start (machine P).compile (false,w)
abbrev date (P w : Word) := clock (machine P).compile (false,w)
abbrev turn (P w : Word) := (machine P).state (false,w)

theorem increment (i : Nat) : residue i+1=residue (i+1) := by
  apply Fin.ext
  change (i%4+1)%4=(i+1)%4
  omega

variable (t : Fin 4) {P w : Word} {k : Nat} (hp : P≠[]) (l : w.length%2^(k+2)=2^k)

theorem next (i : Nat) (r : Meter) :
    listen t (stage P w) r (date P w (i+1))=
    listen t (start (machine P).compile (turn P w i)) (listen t (stage P w) r (date P w i))
      (cost (machine P).compile (turn P w i)) := by
  unfold date stage turn
  rw [clock,plus,Machine.reached,Machine.simulated]

include hp l in
theorem counted (i : Nat) (b : i≤k+1) :
    listen t (stage P w) fresh (date P w i)=some (residue i,false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ne : (turn P w i).2≠[] :=
      Track.prior _ _ _ (Track.Beat.oneNonempty P l) i (by omega)
    rw [next,ih (by omega),read_round _ _ hp _ ne,show (turn P w i).1=false
      from Track.Beat.zeroPhase P l (by omega),←increment]
    rfl

include hp l in
theorem checked :
    listen t (stage P w) fresh (date P w (k+2))=
    if residue (k+1)=t then none else fresh := by
  rw [next,counted t hp l (k+1) (by omega),read_round _ _ hp _ (Track.Beat.oneNonempty P l),
    show (turn P w (k+1)).1=true from Track.Beat.onePhase P l]
  simp [x,tick,fresh]
  split <;> rfl

include l in
theorem after :
    iterateSource CTS.next (stage P w) (date P w (k+2))=stage P (Track.Select P w k) := by
  unfold stage date
  rw [Machine.reached,Track.selected P w k l]

include l in
theorem positive (P : Word) : 0<date P w (k+2) := by
  have e := List.length_pos_iff.mpr (Track.Beat.oneNonempty P l)
  unfold date
  rw [clock,cost,Machine.simulated]
  omega

include hp l in
theorem live (e : residue (k+1)≠t) (n : Nat) :
    listen t (stage P w) fresh (date P w (k+2)+n)=
      listen t (stage P (Track.Select P w k)) fresh n := by
  rw [plus,checked t hp l,if_neg e,after l]

include hp l in
theorem live_before (e : residue (k+1)≠t) (n : Nat) (b : n≤date P w (k+2)) :
    listen t (stage P w) fresh n≠none := by
  intro j
  have u := persists t _ _ j b
  rw [checked t hp l,if_neg e] at u
  contradiction

end Rule30.ForwardLoom.Spur
