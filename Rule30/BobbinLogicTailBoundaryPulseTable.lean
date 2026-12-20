import Rule30.BobbinLogicTailBoundaryPulseTableCodes

/-! Eight independent stored bits at a common synchronous output.
Only the incoming pulse count chooses the address. There is no
interpretation step between the input pulses and the raw cell. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Lookup
open TwentyThree.ArrayBit.Parallel.Ripple (history)



def bits : List Bool → Nat
  | [] => 0
  | b::u => b.toNat+2*bits u

theorem size (u : List Bool) : bits u<2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [bits,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem read (u : List Bool) (i : Nat) (l : i<u.length) :
    (bits u).testBit i=u[i] := by
  induction u generalizing i with
  | nil => simp at l
  | cons b u ih =>
    cases i with
    | zero =>
      rw [bits,Nat.testBit_zero,List.getElem_cons_zero]
      cases b <;> simp
    | succ i =>
      rw [bits,Nat.testBit_succ,show (b.toNat+2*bits u)/2=bits u by cases b <;> simp <;> omega,
        List.getElem_cons_succ]
      exact ih i (by simpa using l)

def index (f : Fin 8 → Bool) := bits (List.ofFn f)
def load (f : Fin 8 → Bool) (s : Tape) :=
  Rec.concat (code (index f)).testBit 794 s

variable {x s : Tape} {n i : Nat}

theorem correct (f : Fin 8 → Bool) (i : Nat) (h : i<8) :
    (index f).testBit i=f ⟨i,h⟩ := by
  rw [index,read _ _ (by simpa using h),List.getElem_ofFn]

theorem query (f : Fin 8 → Bool) (hn : 2≤n) (hi : i<8)
    (q : Future x n ((stack i).reverse++fence)) (d : drop x n=load f s) :
    steps x 580 (n+793)=f ⟨i,hi⟩ := by
  have e := size (List.ofFn f)
  rw [List.length_ofFn] at e
  exact (verify hn hi q (covered (index f) e) (Stage.unpack d).1).trans (correct f i hi)

theorem tail (f : Fin 8 → Bool) (d : drop x n=load f s) : drop x (n+794)=s :=
  (Stage.unpack d).2

end Lookup
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
