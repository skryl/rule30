import Rule30.CopperRondoReturn

/-! At every high-only index the two measured gaps identify a real singleton exactly. The first observation on the read clock only needs seven residues. -/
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

open Track.Latch.Bell (tone)

def pulse (launch : Bool) (f : Nat → Nat) (n : Nat) : Prop :=
  if launch then TrackClock.gap f n%35=3 ∧ TrackClock.gap f (n+1)%35=32
  else TrackClock.gap f n%7=4 ∧ TrackClock.gap f (n+1)%35=3

private theorem small (b : Bool) (d : Nat)
    (a : d%7=tone 2 (20-turn b)) (c : d%5=shade b 2 (20-turn b)) :
    d%35=if b then 32 else 3 := by
  have e : ∀y : Bool,tone 2 (20-turn y)=(if y then 4 else 3) ∧
      shade y 2 (20-turn y)=(if y then 2 else 3) := by decide +kernel
  rw [(e b).1] at a
  rw [(e b).2] at c
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at a c ⊢ <;> omega

theorem match_pair (t : Tuned P) (h : Emitter P v H) {r : Nat → Nat}
    (f : Honest P v r) (b : Bool) (m : Nat) :
    pulse b (dates P v b r) m ↔ Slot P v b (r m) := by
  have a := f m
  have u := f (m+1)
  constructor
  · cases b
    · intro z
      obtain ⟨c,_,d⟩ := decoded t h a u z.1 z.2
      exact singleton h a u c d
    intro z
    obtain ⟨c,_,d⟩ := revealed t h a u z.1 z.2
    exact singleton h a u c d
  intro z
  obtain ⟨x,y⟩ := spacing z a u
  have p := align h z
  have n : r (m+1)%8=2 := by cases b <;> simp [turn,Weave.slot] at x p <;> omega
  have w : r (m+1+1)-r (m+1)=20-turn b := by omega
  have e := Track.Latch.Bell.value t h b u
  have d := five h u (show r (m+1)%8≠5 by omega) b
  rw [w,n] at e d
  have l : TrackClock.gap (dates P v b r) (m+1)%35=if b then 32 else 3 :=
    small b _ e d
  have g := Track.Latch.Bell.value t h b a
  rw [show r (m+1)-r m=turn b by omega,p] at g
  cases b
  · refine ⟨?_,l⟩
    exact g.trans (by decide +kernel)
  refine ⟨?_,l⟩
  have q := five h a (show r m%8≠5 by rw [p];decide) true
  rw [show r (m+1)-r m=turn true by omega,p] at q
  have s : TrackClock.gap (dates P v true r) m%7=3 := g.trans (by decide +kernel)
  have d : TrackClock.gap (dates P v true r) m%5=3 := q.trans (by decide +kernel)
  omega

end Rule30.Copper.Rondo
