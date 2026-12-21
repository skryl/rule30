import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialAddChain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same two-stage arithmetic fires every 3072 ticks, including in
the presence of arbitrary material after ray 16. The first sum and
both high digits add a, b, c and twice d. A one-ray intervention is
kept separate from the unmodified run.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Adder.Chain
open Rule30.Grid.Revisit.Visit
variable {a₁ b₁ c₁ d₁ : Bool}

def Set (s : Tape) (a b c d : Bool) := ∀j<17,s j=(word a b c d).testBit j
def due (l : Nat) := 3072*l+56

theorem reset (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    Set (applyAt quick (256*l) s) a₁ b₁ c₁ d₁ := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm,shift]
    intro j hj
    change fillTrace (stack 256) _ j=_
    rw [fillLocalMany ih _ _ hj,Repeat.many_ok]
    have g := congrArg (fun w : Nat=>w.testBit j) (hold a₁ b₁ c₁ d₁)
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using g

theorem read (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    ∀j<17,Degree.traceAt s (due l) j=(after a₁ b₁ c₁ d₁).testBit j := by
  have e : Quad.Pulse.Beat.Toggle.strip (due l)=Quad.Pulse.Beat.Toggle.strip 56++stack (256*l) := by
    rw [Quad.Pulse.Beat.Toggle.strip,Quad.Pulse.Beat.Toggle.strip,due,
      show (3072*l+56)%12=56%12 by omega,show (3072*l+56)/12=56/12+256*l by omega,
      stack,stack,stack,append_train,List.append_assoc]
  intro j hj
  rw [Degree.equation,e,fill_append]
  have u := fillLocalMany (reset h l) (Quad.Pulse.Beat.Toggle.strip 56) _ hj
  exact u.trans (congrFun (Repeat.many_ok _ _) j)

theorem stage (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    let y := Degree.traceAt s (due l)
    let q := carryBit a₁ b₁ c₁
    y 13=sum a₁ b₁ c₁ ∧ y 14=q ∧ y 15=(d₁ ^^ (a₁ && b₁ && c₁)) ∧ y 16=(d₁ ^^ q) := by
  dsimp only
  have e := read h l
  rw [e 13 (by decide),e 14 (by decide),e 15 (by decide),e 16 (by decide)]
  exact lowCheck _ _ _ _

theorem physical (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    let y := Degree.traceAt s (due l)
    let q := carryBit a₁ b₁ c₁
    y 13=sum a₁ b₁ c₁ ∧ y 14=q ∧ y 16=(d₁ ^^ q) ∧
    Degree.traceAt s (due l+1) 16=(d₁ && q) := by
  obtain ⟨a,b,c,d⟩ := stage h l
  refine ⟨a,b,d,?_⟩
  rw [Degree.step _ _ 14,d,c,b,mask]
  exact (by decide : ∀v w : Bool,(v ^^ w ^^ (v || w))=(v && w)) _ _

theorem total (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    let y := Degree.traceAt s (due l)
    (y 13).toNat + 2*(y 16).toNat + 4*(Degree.traceAt s (due l+1) 16).toNat =
      a₁.toNat+b₁.toNat+c₁.toNat+2*d₁.toNat := by
  obtain ⟨a,_,b,c⟩ := physical h l
  dsimp only
  rw [a,b,c]
  exact (by decide : ∀a b c d : Bool,
    (sum a b c).toNat+2*(d ^^ carryBit a b c).toNat+4*(d && carryBit a b c).toNat=
      a.toNat+b.toNat+c.toNat+2*d.toNat) _ _ _ _

theorem change (h : Set s a₁ b₁ c₁ d₁) (l : Nat) :
    let y := Degree.traceAt s (due l)
    let z := RingScan.replace y 14 (!y 14)
    push z 16 ≠ Degree.traceAt s (due l+1) 16 ↔ d₁=(a₁ && b₁ && c₁) := by
  obtain ⟨_,_,c,_⟩ := stage h l
  dsimp only
  rw [show 16=14+2 by rfl,push,Degree.step _ _ 14]
  simp only [RingScan.replace,show 14+2≠14 by decide,show 14+1≠14 by decide,if_false,if_true]
  rw [show 14+1=15 by rfl,c]
  exact (by decide : ∀a b c d : Bool,(a ^^ ((c ^^ d) || (!b)))≠(a ^^ ((c ^^ d) || b)) ↔ c=d) _ _ _ _

end Adder.Chain

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
