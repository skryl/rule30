import Rule30.TrackSingletonPort

/-! Each mounted table has the same western period and eastern blank tail.
Halt iff a *canonical* moving visit goes low on one sender, equivalently
iff **some** member of the selected family gives a stationary signal. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false

open Weave.Counter (Program)
open Queue.Tower.Sentry.Canal.Solo.Gate (entry bound)

theorem borders (P w : Word) (k n : Nat) :
    let q := base P
    let t := tick q P w k
    let x := (mount P w k n).x
    (∀i<bound t n,x i=Quick.Seven.Library.Steer.wall 0 i) ∧
      ∀i≥entry t n+(↑(raw P).length+2)-q.tap (rank k),x i=false := by
  refine ⟨Solo.Gate.lower _ _ _,?_⟩
  intro i hi
  let q := base P
  let t := tick q P w k
  let r : Int := ↑(raw P).length+2
  have h : q.tap (rank k)≤q.d := by unfold Clock.tap;omega
  have g : q.d≤r := (Queue.Flare.Focus.room (raw P)).1
  have b : (sender q w).tap (rank k)=q.tap (rank k) := Queue.Flare.Focus.location q _ _
  change entry t n+r-q.tap (rank k)≤i at hi
  change Landing.board (sender q w) (rank k) t n i=false
  rw [Landing.board,Solo.Gate.upper _ _ _ _ (by omega),Landing.source,b]
  exact (outside P w).2 _ (by change r≤_+q.tap (rank k);omega)

theorem mounted {P w : Word} (a : Approaches P w) (hP : 0<P.length) (n : Nat) :
    (∃k,Welcome.seen (mount P w k n).x) ↔ Weave.Stops (machine P).compile (false,w) := by
  rw [←reaches (base P) a hP]
  exact exists_congr (fun k => (placed (base P) P w k n).2.1)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

def input := Twin.word Universal.program (Universal.initial p s)

theorem fixed :
    (∃k,lamp (base Twin.Fixed.P) Twin.Fixed.P (input p s) k
      (sender (base Twin.Fixed.P) (input p s)).x) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (reaches (base Twin.Fixed.P) (Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Twin.Fixed.nonempty)).trans (Twin.Fixed.correct p s)

theorem family (n : Nat) :
    (∃k,Welcome.seen (mount Twin.Fixed.P (input p s) k n).x) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (mounted (Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Twin.Fixed.nonempty) n).trans (Twin.Fixed.correct p s)

end Rule30.TrackSingleton
