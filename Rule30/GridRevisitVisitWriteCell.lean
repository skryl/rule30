import Rule30.GridRevisitVisitWriteState

/-!
Turn a closed six-ray packet into an instruction on any compatible
input. The data bit need not have come from a precomputed odometer
and no precondition at all is placed on the seventh or later rays.
-/
namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
open Command (Opcode)
open Logic (Six chunk)
variable {s : Tape} {u : Opcode}

def phaseIndex (k : Phase4) (b : Bool) : Fin 8 :=
  if (chunk 0 false k).testBit 5=b then ⟨k.val,by omega⟩ else ⟨k.val+4,by omega⟩

theorem covers (h : Data s a b) :
    ∃j : Fin 8, j.val%4=a%4 ∧ Six s (chunk 0 false j) := by
  have f : ∀k : Phase4,∀b : Bool, let j := phaseIndex k b
      j.val%4=k.val ∧ (chunk 0 false j).testBit 5=b ∧
      ∀r : Fin 5,(chunk 0 false j).testBit r=(coded (phase 0 k) false).testBit r :=
    by decide +kernel
  let j := phaseIndex ⟨a%4,by omega⟩ b
  obtain ⟨l,e,d⟩ := f ⟨a%4,by omega⟩ b
  have g : phase 0 (a%4)=phase 0 a := by
    apply Fin.ext
    unfold phase
    dsimp only
    omega
  refine ⟨j,l,?_⟩
  intro r v
  by_cases t : r=5
  · rw [t,h.2,e]
  have w := d ⟨r,by omega⟩
  dsimp only at w
  rw [w,g]
  exact h.1 _ (by omega)

theorem cell (h : Data s a b) (u : Opcode) :
    Data (applyTo u s) a (evaluate u a b) := by
  obtain ⟨j,l,e⟩ := covers h
  have w : Six s (chunk 0 false (j.val%8)) := by
    rwa [Nat.mod_eq_of_lt j.isLt]
  obtain ⟨f,g⟩ := closed u w
  constructor
  · exact fun k t => (f k t).trans (h.1 k t)
  rw [g,evaluate,l,h.2]
  rfl

theorem effect (h : Stores s (phase 0 a) false) (u : Opcode) :
    (∀k<5,applyTo u s k=s k) ∧
    applyTo u s 5=(s 5 ^^ u.val.testBit (a%4)) := by
  obtain ⟨g,z⟩ := cell (s:=s) (a:=a) (b:=s 5) ⟨h,rfl⟩ u
  exact ⟨fun k l => (g k l).trans (h k l).symm,z⟩

theorem reverse (h : Data s a b) (u : Opcode) :
    Data (applyTo u (applyTo u s)) a b := by
  have e := cell (cell h u) u
  simpa [evaluate,Bool.xor_assoc] using e

theorem transfer (h : Stores s (phase 0 a) false) (i : Nat) :
    Stores (fillTrace (stack i) s) (phase 0 (a+i)) false := by
  have e := h.turns i
  have z : phase (phase 0 a) i=phase 0 (a+i) := by
    apply Fin.ext
    unfold phase
    dsimp only
    omega
  rwa [z] at e

end Rule30.Grid.Revisit.Visit.Write
