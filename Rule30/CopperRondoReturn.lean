import Rule30.CopperRondoClassify

/-! A phase-zero singleton emits its three highs at relative ranks 0, 10, 20. The phase-four singleton instead has 0, 14, 20. Both spacings are forced on the honest high stream. -/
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

def Slot (P v : Word) (b : Bool) (i : Nat) :=
  iterateSource CTS.next (initial P v) i=Weave.start (machine P).compile (b,[false])

def turn (b : Bool) := if b then 14 else 10

variable {b : Bool}

theorem align (h : Emitter P v H) (s : Slot P v b i) : i%8=(Weave.slot b).val := by
  unfold Slot at s
  rw [←Track.Latch.Clock.phase h,s];rfl

theorem singleton (h : Emitter P v H) (a : Adj (initial P v) i j)
    (u : Adj (initial P v) j k) (e : i%8=(Weave.slot b).val) (l : k=i+20) :
    Slot P v b i := by
  have d : i%4=0 := by cases b <;> simp [Weave.slot] at e <;> omega
  obtain ⟨p,q⟩ := (Minuet.witness h).mpr ⟨d,a.1,l ▸ u.2.1⟩
  have r := (align h (b:=p) q).symm.trans e
  have f : p=b := by cases p <;> cases b <;> first | rfl | contradiction
  subst p
  exact q

theorem shift (P : Word) (b : Bool) :
    iterateSource CTS.next (seed P) (if b then 20 else 0)=
      Weave.start (machine P).compile (b,[false]) := by
  cases b
  · rfl
  exact Track.Latch.half _ false

theorem heads_at (s : Slot P v b i) (n : Nat) (l : n≤20) :
    High (initial P v) (i+n) ↔ n=0 ∨ n=turn b ∨ n=20 := by
  unfold Slot at s
  rw [High,Code.plus,s,←shift,←Code.plus]
  change High (seed P) (_+n) ↔ _
  rw [Track.Latch.high_iff]
  cases b <;> simp [turn] <;> omega

theorem spacing (s : Slot P v b i) (a : Adj (initial P v) i j)
    (u : Adj (initial P v) j k) : j=i+turn b ∧ k=i+20 := by
  have f : 0<turn b ∧ turn b<20 := by cases b <;> decide
  have q : j=i+turn b := by
    apply a.unique
    refine ⟨a.1,(heads_at s _ (by omega)).mpr (by omega),by omega,?_⟩
    intro z x y r
    rw [show z=i+(z-i) by omega,heads_at s _ (by omega)] at r
    omega
  refine ⟨q,u.unique ⟨u.1,(heads_at s _ (by omega)).mpr (by omega),by omega,?_⟩⟩
  intro z x y r
  rw [show z=i+(z-i) by omega,heads_at s _ (by omega)] at r
  omega

end Rule30.Copper.Rondo
