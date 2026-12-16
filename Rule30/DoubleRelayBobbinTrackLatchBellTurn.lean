import Rule30.DoubleRelayBobbinTrackLatchBellStream
import Rule30.DoubleRelayBobbinTrackFiring

/-! A fourteen-command gap can only start at the last bit of an X
generation. Unless it is a singleton, the previous X bit lies no more
than nine commands before it. Thus a ten followed by a fourteen is
already a certificate of convergence. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false

variable {p : CTS.Program} {x y : CTS.Config p} {i j k : Nat} {P v : Word} {H : Prop}

def Prior (x : CTS.Config p) (j : Nat) :=
  ∀k,k<j → j<k+10 → ¬High x k

theorem Prior.shift (g : Prior x j) (n : Nat) (l : n≤j)
    (e : iterateSource CTS.next x n=y) : Prior y (j-n) := by
  subst y
  intro k a b
  rw [High,←Code.plus]
  exact g _ (by omega) (by omega)

theorem adjacent_last (P : Word) (s : State) (h : 2≤s.2.length)
    (g : Adj (Weave.start (machine P).compile s) i j)
    (d : j=i+14) (l : i<8*s.2.length) :
    ¬Prior (Weave.start (machine P).compile s) i := by
  let x := Weave.start (machine P).compile s
  let y := Weave.pivot (machine P).compile s.1 (Weave.stream (machine P).compile s)
  have a : x.tape.length=8*s.2.length := Weave.length s.2
  have e : iterateSource CTS.next x x.tape.length=y := by rw [a];exact Weave.middleAt _ _
  have z : s.2≠[] := List.length_pos_iff.mp (by omega)
  rcases g.cross (wordX z) (wordY P s.1 z) e (by change i<x.tape.length;omega)
    with b|⟨b,n,c,r⟩
  · have := b.2.1
    omega
  change endX (x.tape.length-i) at b
  change j=x.tape.length+n at r
  unfold endX at b
  unfold beginY at c
  have u : i+8=8*s.2.length := by omega
  let t := s.2.length-2
  have q : t<s.2.length := by unfold t;omega
  let bit := s.2[t]
  have f : s.2[t]?=some bit := List.getElem?_eq_getElem q
  let m := 8*t+bit.toNat
  have m0 : 8*(s.2.length-2)≤m ∧ m≤8*(s.2.length-2)+1 := by
    change 8*t≤8*t+bit.toNat ∧ 8*t+bit.toNat≤8*t+1
    have : bit.toNat≤1 := by cases bit <;> decide
    omega
  intro w
  exact w m (by omega) (by omega)
    ((Timing.cut x m (by omega)).2.trans (Shape.first_high f))

theorem middle_bound (P : Word) (s : State) (h : s.2≠[])
    (g : Adj (Weave.pivot (machine P).compile s.1 (Weave.stream (machine P).compile s)) i j)
    (l : i<(Weave.middle (Weave.stream (machine P).compile s)).length) : j<i+14 := by
  let c := (machine P).compile
  let x := Weave.pivot c s.1 (Weave.stream c s)
  let y := Weave.start c ((machine P).turn s)
  have e : iterateSource CTS.next x x.tape.length=y := by
    rw [Code.cycle]
    change Code.pass (Weave.pivot _ _ _)=_
    rw [Weave.second]
    exact congrArg (Weave.start c) ((machine P).exactly s)
  have z : ((machine P).turn s).2≠[] := by
    have := retain P s
    exact List.length_pos_iff.mp (by have := List.length_pos_iff.mpr h;omega)
  have w : Segment x.tape (beginY s.1) (endY s.1) := wordY P s.1 h
  rcases g.cross w (wordX z) e l with b|⟨b,n,f,r⟩
  · have := b.2.1
    omega
  change endY s.1 (x.tape.length-i) at b
  change j=x.tape.length+n at r
  unfold beginX at f
  unfold endY at b
  split at b <;> omega

theorem isolated (P : Word) (s : State) (h : ∀n,2≤((machine P).state s n).2.length)
    (g : Adj (Weave.start (machine P).compile s) i j) (d : j=i+14) :
    ¬Prior (Weave.start (machine P).compile s) i := by
  induction i using Nat.strongRecOn generalizing j s with
  | ind i ih =>
    have w : 2≤s.2.length := h 0
    by_cases l : i<8*s.2.length
    · exact adjacent_last P s w g d l
    let c := (machine P).compile
    let n := Weave.cost c s
    have u : 0<n := by unfold n Weave.cost;omega
    by_cases r : i<n
    · have a := g.drop _ (by omega : 8*s.2.length≤i) (Weave.middleAt c s)
      have b := middle_bound P s (List.length_pos_iff.mp (by omega)) a
        (by unfold n Weave.cost c at r;omega)
      omega
    have t (k : Nat) : 2≤((machine P).state (Weave.turn c s) k).2.length := by
      have y := h (1+k)
      rw [Weave.Machine.advance] at y
      rw [show Weave.turn c s=(machine P).turn s from (machine P).exactly s]
      exact y
    intro a
    exact ih (i-n) (by omega) _ t (g.drop n (by omega) (Weave.step c s))
      (by omega) (a.shift n (by omega) (Weave.step c s))

theorem ten_fourteen (h : Emitter P v H) (a : Adj (initial P v) i j)
    (b : Adj (initial P v) j k) (u : j=i+10) (w : k=j+14) : H := by
  have z : v≠[] := fun e => h.ongoing 0 ((Weave.empty v).mpr e)
  apply h.explicit.mp
  apply (occurs P (false,v) z).mpr
  apply Classical.byContradiction
  intro no
  have thickly (n : Nat) : 2≤((machine P).state (false,v) n).2.length := by
    have l := thick P (false,v) z n
    have g : ((machine P).state (false,v) n).2.length≠1 := fun e => no ⟨n,e⟩
    omega
  exact isolated P (false,v) thickly b w (fun q l r => a.2.2.2 q (by omega) l)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
