import Rule30.SelectorWeightedFinite
import Rule30.BobbinLogicTailBoundaryPulseTable

/-!
One finite symbolic program, without replicated address bits.
A compatible passive program works at any capacity. Here the
certified family has capacity eight. Each program is fixed
independently of the three freely changeable address cells.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

namespace ROM
open Echo.Post.Lookup

/-- Any certified table can follow a weighted address circuit. -/
theorem connect {t f v : Nat} (cert : valid r t k f v=true) (l : total w a<k) :
    let whenReady := ticks w+(26+t+12*(k-1))
    let edge := cut w+(r+1)
    let x := finite w a (Rec.concat v.testBit (r+2) s) (r+1)
    run x whenReady (↑whenReady-↑edge)=f.testBit (total w a) := by
  dsimp only
  rw [tap _ _ _ _ _ (by omega),steps_add]
  obtain ⟨h,d⟩ := prepared w a (Rec.concat v.testBit (r+2) s)
  exact verify (by unfold cut;omega) l h cert (Stage.unpack d).1

def program (f : Fin 8 → Bool) (a : Tape) :=
  finite (digits 1 3) a (Echo.Post.Lookup.load f (fun _ => false)) 793

theorem eight (f : Fin 8 → Bool) (a : Tape) (l : total (digits 1 3) a<8) :
    run (program f a) 2816 (-1397)=f ⟨total (digits 1 3) a,l⟩ := by
  have e := Echo.Post.Lookup.size (List.ofFn f)
  rw [List.length_ofFn] at e
  exact (connect (s:=fun _ => false) (covered (Echo.Post.Lookup.index f) e) l).trans (Echo.Post.Lookup.correct f _ l)

theorem binaryRead (f : Fin 8 → Bool) (x : Fin 8) :
    run (program f x.val.testBit) 2816 (-1397)=f x := by
  have q : total (digits 1 3) x.val.testBit=x.val := (binary 1 3 _ x.isLt).trans (Nat.one_mul _)
  exact (eight f _ (by rw [q];exact x.isLt)).trans (congrArg f (Fin.ext q))

theorem exterior (f : Fin 8 → Bool) (a : Tape) {p : Int} (h : p < -4213 ∨ 0<p) :
    program f a p=false := blank _ _ _ _ h

theorem ports (f : Fin 8 → Bool) (a : Tape) :
    program f a (-363)=a 0 ∧ program f a (-1049)=a 1 ∧ program f a (-1887)=a 2 :=
  ⟨input (digits 1 3) a (Echo.Post.Lookup.load f (fun _ => false)) 793 (j:=0) (by decide),
   input (digits 1 3) a (Echo.Post.Lookup.load f (fun _ => false)) 793 (j:=1) (by decide),
   input (digits 1 3) a (Echo.Post.Lookup.load f (fun _ => false)) 793 (j:=2) (by decide)⟩

theorem untouched (f : Fin 8 → Bool) (a b : Tape) {p : Int}
    (h₀ : p≠ -363) (h₁ : p≠ -1049) (h₂ : p≠ -1887) :
    program f a p=program f b p := by
  have h := fixedWire (digits 1 3) (Echo.Post.Lookup.load f (fun _ => false)) 793 p
  cases c : wire (digits 1 3) p with
  | none => rw [c] at h; exact h a b
  | some j =>
    obtain ⟨l,rfl⟩ := wire_eq.mp c
    rw [count] at l
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact (h₀ rfl).elim
    · exact (h₁ rfl).elim
    · exact (h₂ rfl).elim

end ROM
end Rule30.Selector.Weighted
