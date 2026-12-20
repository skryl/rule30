import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramScan

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An exceptional outgoing stock makes the incoming pulse and
a complete high carry marker have exactly the same effect.
Two selected raw rays suffice. The two transformations can
differ at an intermediate tick while restoring every later field.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def Open (s : Tape) := s 0=false ∧ s 1=true
def first := (digits "20021220").reverse

variable {x y s : Tape} {n i k : Nat}

private theorem cancelPair (h : x 0=true) (g : x 1=false) :
    fill hot (fill warm x)=fill cold (fill cold x) := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 =>
    simp [fill,push,h,g,Carry.opened,Carry.bit] <;> decide
  | n+4 => rfl

private theorem middle (h : Open s) :
    fillTrace first s 0=true ∧ fillTrace first s 1=false := by
  have a : ∀j<2,s j=(2:Nat).testBit j := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl
    · exact h.1
    exact h.2
  rw [fillLocalMany a _ 0 (by decide),fillLocalMany a _ 1 (by decide),Repeat.many_ok]
  decide +kernel

theorem same (h : Open s) : fillTrace (register true).reverse s=fillTrace history s := by
  have a := middle h
  change fill cold (fill hot (fill cold (fill cold (fillTrace first s))))=
    fill cold (fill hot (fill hot (fill warm (fillTrace first s))))
  rw [cancelPair a.1 a.2]

theorem initial (s : Tape) : fillTrace history s 0=s 0 ∧ fillTrace history s 1=s 1 := by
  simp only [show history=[cold,hot,hot,warm,cold,hot,hot,warm,hot,cold,cold,hot] by rfl,
    fillTrace,fill]
  cases s 0 <;> cases s 1 <;> decide +kernel

theorem reserveOpen (k : Nat) (h : Open s) : Open (reserve k s) := by
  have a (u : Tape) (r : Nat) :
      fillTrace (stack r) u 0=u 0 ∧ fillTrace (stack r) u 1=u 1 := by
    induction r with
    | zero => exact ⟨rfl,rfl⟩
    | succ r ih =>
      rw [stack,Twin.train,fill_append]
      obtain ⟨p,q⟩ := initial (fillTrace (stack r) u)
      exact ⟨p.trans ih.1,q.trans ih.2⟩
  have b := a (reserve k s) k
  rw [reserve,Repeat.packed] at b
  exact ⟨b.1.symm.trans h.1,b.2.symm.trans h.2⟩

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
