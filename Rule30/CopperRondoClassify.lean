import Rule30.CopperRondoObserve

/-! A finite check of eight phases and nine spacings. Two intervals between genuine high commands recover a singleton return without the intervening low pulses. -/
namespace Rule30.Copper.Rondo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open Track.Latch.Bell (tone legal)

def Cases (p d : Nat) : Prop :=
  (tone p d=3 →
    ((p≠5 → shade false p d=3) → (p=2 ∧ d=10) ∨ (p=5 ∧ d=8)) ∧
    ((p≠5 → shade true p d=3) → (p=4 ∧ d=14) ∨ (p=5 ∧ d=8))) ∧
  (tone p d=4 → (p+d)%8≠5 ∧ ((p≠5 → shade true p d=2) → (p=2 ∧ d=6) ∨ (p=6 ∧ d=8)))

set_option synthInstance.maxSize 6000 in
set_option maxHeartbeats 2200000 in
private theorem tested : ∀p : Fin 8,∀n : Fin 9,
    valid p.val (n.val+6) → Cases p.val (n.val+6) := by
  simp only [valid,Cases]
  decide +kernel

theorem classify (h : Emitter P v H) (a : Adj (initial P v) i j) : Cases (i%8) (j-i) := by
  have g := Track.Latch.Bell.legal h a
  have l := g.1
  have u := g.2.1
  have e := tested ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at e
  rw [show j-i-6+6=j-i by omega] at e
  exact e g

theorem decoded (t : Tuned P) (h : Emitter P v H) (a : Adj (initial P v) i j)
    (b : Adj (initial P v) j k) (r : (trace P v false j-trace P v false i)%7=4)
    (s : (trace P v false k-trace P v false j)%35=3) :
    i%8=0 ∧ j=i+10 ∧ k=i+20 := by
  rw [Track.Latch.Bell.value t h false a] at r
  have y := (Track.Latch.Bell.refine_edge (Track.Latch.Bell.legal h a)).1 r
  have z : tone (j%8) (k-j)=3 := by
    rw [←Track.Latch.Bell.value t h false b]
    omega
  have f : j%8≠5 → shade false (j%8) (k-j)=3 := by
    intro v
    rw [←five h b v]
    omega
  have g := ((classify h b).1 z).1 f
  have q := a.2.2.1
  have w := b.2.2.1
  rcases g with ⟨e,l⟩|⟨e,_⟩
  · have m := y.2.2 (Or.inl e)
    omega
  have c := ((classify h a).2 r).1
  omega

theorem revealed (t : Tuned P) (h : Emitter P v H) (a : Adj (initial P v) i j)
    (b : Adj (initial P v) j k) (r : (trace P v true j-trace P v true i)%35=3)
    (s : (trace P v true k-trace P v true j)%35=32) :
    i%8=4 ∧ j=i+14 ∧ k=i+20 := by
  have u : tone (i%8) (j-i)=3 := by rw [←Track.Latch.Bell.value t h true a];omega
  have w : tone (j%8) (k-j)=4 := by rw [←Track.Latch.Bell.value t h true b];omega
  have m : i%8≠5 → shade true (i%8) (j-i)=3 := by
    intro e
    rw [←five h a e]
    omega
  have n : j%8≠5 → shade true (j%8) (k-j)=2 := by
    intro e
    rw [←five h b e]
    omega
  have g := ((classify h a).1 u).2 m
  have f := ((classify h b).2 w).2 n
  have l := a.2.2.1
  have q := b.2.2.1
  omega

end Rule30.Copper.Rondo
