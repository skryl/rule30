import Rule30.CopperSoloTime

/-! Five possible accepted high-to-high spacings leave only one match of length two. It spans the phase-four singleton and the next phase-zero singleton. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

def Edges (p d : Nat) :=
  (p=2 ∧ d=6) ∨ (p=4 ∧ d=14) ∨ (p=6 ∧ d=7) ∨ (p=6 ∧ d=10) ∨ (p=7 ∧ d=9)

set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 1600000 in
private theorem checked :
    ∀p : Fin 8,∀n : Fin 9,let d := n.val+6
      valid p.val d → (5≤tone p.val d ↔ Edges p.val d) := by
  simp only [valid,Edges]
  decide +kernel

theorem accepted (t : Tuned P) (h : Emitter P v H) (a : Adj (initial P v) i j) :
    5≤(clock P v j-clock P v i)%7 ↔ Edges (i%8) (j-i) := by
  have g := Track.Latch.Bell.legal h a
  have l := g.1
  have u := g.2.1
  have e := checked ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at e
  rw [show j-i-6+6=j-i by omega] at e
  rw [difference t h a]
  exact e g

def Double (D : Nat → Nat) (m : Nat) :=
  5≤TrackClock.gap D m%7 ∧ 5≤TrackClock.gap D (m+1)%7

variable {r : Nat → Nat}

theorem pair (t : Tuned P) (h : Emitter P v H) (g : Honest P v r) (m : Nat) :
    Double (fun i => clock P v (r i)) m ↔ Slot P v true (r m) := by
  have a := g m
  have c := g (m+1)
  have e := a.2.2.1
  have f := c.2.2.1
  rw [Double,TrackClock.gap,TrackClock.gap,accepted t h a,accepted t h c]
  constructor
  · rintro ⟨u,w⟩
    unfold Edges at u w
    apply Rondo.singleton h a c
    · change r m%8=4
      omega
    omega
  intro s
  obtain ⟨z,y⟩ := Rondo.spacing s a c
  change r (m+1)=r m+14 at z
  have p : r m%8=4 := Rondo.align h s
  unfold Edges
  omega

theorem cadence (t : Tuned P) (h : Emitter P v H) (g : Honest P v r) (n : Nat) :
    (∃m,n≤m ∧ ∀l,Double (fun i => clock P v (r i)) (m+l) ↔ l%4=0) ↔ H := by
  simp only [pair t h g,←Rondo.match_pair t h g]
  exact Rondo.recover t h g true n

end Rule30.Copper.Solo
