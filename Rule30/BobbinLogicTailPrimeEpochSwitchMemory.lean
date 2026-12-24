import Rule30.BobbinLogicTailPrimeEpochSwitchGrowth
import Rule30.BobbinLogicTailPrimeEpochSwitchCycle

/-!
All four generated gate inputs coexist with every finite word in
a common sequence of higher payload digits. The operand and the
exteriors are fixed before the desired width and word are chosen.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {s u : Tape} {b : Bool} {d : Nat}

private theorem first_seven (h : read s=read u) : Same 7 s u := by
  simp only [read,State.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨a,⟨c,e⟩,⟨f,g⟩,r,w⟩ := h
  intro i l
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact f
  · exact c
  · exact e
  · exact g
  · exact r
  · exact w

private def parity (b : Bool) : Nat → Bool
  | 0 => false
  | j+1 => parity b j ^^ toggle false (model b j)

private theorem parity16 (b : Bool) : parity b 16=true := by
  decide +revert +kernel

private theorem history (h : read s=initial b) (j : Nat) :
    visit false s j 7=(s 7 ^^ parity b j) := by
  induction j with
  | zero => rw [start,parity,Bool.xor_false]
  | succ j ih => rw [next_bit,ih,follows h,parity,Bool.xor_assoc]

/-- The cell receiving the second toggle is precisely the first
    higher digit beyond the repeating seven-bit state. -/
theorem eighth (h : read s=initial b) : Digit false s 4 7 := by
  constructor
  · apply first_seven
    change state false s (0+16*1)=read s
    rw [follows h,repeats,h]
    cases b <;> decide
  change visit false s 16 7≠s 7
  rw [history h,parity16,Bool.xor_true]
  simp

private theorem exact_position (h : read s=initial b) (r : Digit false s 4 d) : d=7 := by
  have e := eighth h
  have lo : ¬d<7 := fun l => r.2 (e.1 _ l)
  have hi : ¬7<d := fun l => e.2 (r.1 _ l)
  omega

/-- At the work-cell entry itself, any high word occurs at any of
    the four gates, with exact spacing 16 times 2^m commands. -/
theorem simultaneous (h : read s=initial b) (e : Edge s d) :
    ∃R : Nat → Nat,R 0=7 ∧ (∀i,R i<R (i+1)) ∧ (∀i,R i≤d+24576*2^(4+i)) ∧
      ∀ (hit marker : Bool) (m : Nat) (w : Fin m → Bool),
        ∃a<2^m,∀q,
          let j := phase hit marker+16*q
          Pulse s b hit marker j ∧
            ((∀i : Fin m,visit false s (j+2) (R i.val)=w i) ↔ q%2^m=a) := by
  obtain ⟨R,l,g,p⟩ := hierarchy e false
  refine ⟨fun i => R (4+i),exact_position h (p 4),fun i => g (4+i),fun i => l (4+i),?_⟩
  intro hit marker m w
  let t := phase hit marker
  have f := digits p (t+2) 4
  obtain ⟨a,u,y⟩ := f.find m w
  refine ⟨a,u,fun q => ⟨pulse h hit marker q,?_⟩⟩
  have x := f.exact m q a
  rw [y,Nat.mod_eq_of_lt u,funext_iff] at x
  rw [show phase hit marker+16*q+2=t+2+2^4*q by unfold t;omega]
  exact x

/-- Seven fixed literal sites except for the work bit; the remaining
    payload can be any tape, in particular any finite word followed by zeros. -/
def input (b : Bool) (tail : Tape) : Tape := fun i =>
  if i<6 then (19:Nat).testBit i else if i=6 then b else tail (i-7)

theorem installed (b : Bool) (tail : Tape) : read (input b tail)=initial b := by
  cases b <;> rfl

theorem blank (b : Bool) : ∃d, Edge (input b empty) d := by
  cases b
  · refine ⟨4,rfl,fun j l => ?_⟩
    by_cases p : j=5
    · subst j;rfl
    simp [input,empty,show ¬j<6 by omega]
  refine ⟨6,rfl,fun j l => ?_⟩
  simp [input,empty,show ¬j<6 by omega,show j≠6 by omega]

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
