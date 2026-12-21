import Rule30.BobbinLogicTailPrimeRotorProgram
import Rule30.ComplexityUnsigned

/-!
A positive literal compiler with a fixed, unscheduled answer strobe.
The answer is a single raw cell on the first row containing the bell
at its fixed location. All formulas report, including false formulas.
No assertion is made about subsequent rows.
-/
namespace Rule30.Complexity.Positive.Receiver
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Rotor.Program
open Pulse.Five (Formula)
open Two.Barrington (rank)
open Rule30.Selector.Weighted.Receiver.Live (bell)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α : Type}

def code (f : Formula α) (a : α → Bool) := (plan f).map (load a)
def board (f : Formula α) (a : α → Bool) := Rotor.Program.board (code f a)

def wire (f : Formula α) (p : Int) : Pin α :=
  let v := plan f
  let z := p-↑(anchor v.length)
  if -↑(36+9586*v.length:Nat)<z then layout z [] v else
    if board f (fun _ => false) p then .o else .z

def deadline (f : Formula α) := last (plan f).length
def width (f : Formula α) := size (plan f).length
def top (f : Formula α) : Int := ↑(anchor (plan f).length)

theorem length (f : Formula α) (a : α → Bool) : (code f a).length=(plan f).length :=
  List.length_map _

theorem projects (f : Formula α) (a : α → Bool) (p : Int) :
    load a (wire f p)=board f a p := by
  unfold wire
  by_cases h : -↑(36+9586*(plan f).length:Nat)<p-↑(anchor (plan f).length)
  · simp only [if_pos h,cell,List.nil_append,board]
    rw [copied _ _ (by rw [length];exact h),length]
    rfl
  simp only [if_neg h]
  have g : board f a p=board f (fun _ => false) p := by
    apply fixed
    · rw [length,length]
    rw [length]
    omega
  rw [g]
  cases board f (fun _ => false) p <;> rfl

theorem blank (f : Formula α) (a : α → Bool) (p : Int)
    (e : p≤top f-↑(width f) ∨ top f<p) : board f a p=false := by
  apply Rotor.Program.blank
  rw [length]
  exact e

/-- The earlier row at which the word occurs is unique. The definition
of first occurrence has no program-specific timing parameter. -/
theorem timing (f : Formula α) (a : α → Bool) (t : Nat) :
    Rotor.Terminal.First (board f a) t ↔
      t=65422+672*epochs (plan f).length+168*(f.eval a).toNat := by
  have g : bit (code f a)=f.eval a := answer f a
  rw [board,first,clock,Rotor.Terminal.date,Rotor.Program.rank,length,g]
  omega

theorem existsAnswer (f : Formula α) (a : α → Bool) :
    ∃t≤deadline f, Rotor.Terminal.First (board f a) t := by
  refine ⟨clock (code f a),?_,(first _ _).mpr rfl⟩
  have e := Rotor.Program.bound (code f a)
  rw [length] at e
  exact e

theorem read (f : Formula α) (a : α → Bool) (t : Nat)
    (h : Rotor.Terminal.First (board f a) t) :
    Rule30.run (board f a) t (-8953)=f.eval a :=
  (decision (code f a) t h).trans (answer f a)

theorem resources (f : Formula α) :
    width f≤500000*4^Two.Barrington.rank f ∧ deadline f≤350000*4^Two.Barrington.rank f := by
  have e := costs (plan f).length
  have l : 3*(plan f).length+7≤43*4^Two.Barrington.rank f := Positive.bound f .a true
  have v : 0<(4:Nat)^Two.Barrington.rank f := Nat.pow_pos (by decide)
  unfold width deadline
  omega

theorem polynomial (f : Formula α) (n c : Nat) (h : 2^Two.Barrington.rank f≤n^c) :
    width f≤500000*n^(2*c) ∧ deadline f≤350000*n^(2*c) := by
  have e : 4^Two.Barrington.rank f≤n^(2*c) := by
    rw [Nat.mul_comm 2 c,Nat.pow_mul,show (4:Nat)=2^2 by decide,←Nat.pow_mul,
      Nat.mul_comm 2 (Two.Barrington.rank f),Nat.pow_mul]
    exact Nat.pow_le_pow_left h _
  exact ⟨Nat.le_trans (resources f).1 (Nat.mul_le_mul_left _ e),
    Nat.le_trans (resources f).2 (Nat.mul_le_mul_left _ e)⟩

/-- Expand a layered circuit, then install its formula using positive
literal copies. Every input uses the same stencil and first-word rule. -/
theorem circuit {m : Nat} (x : Fin m → Balanced.Source α)
    (us : List (Balanced.Layer m)) (j : Fin m) (n c : Nat) (h : 2^us.length≤n^c) :
    ∃ (v : Int → Pin α) (p : Int), ∀a : α → Bool,
      let y : Row := fun z => load a (v z)
      (∀z : Int, (z≤p-↑(500000*n^(2*c):Nat) ∨ p<z) → y z=false) ∧
      (∃t≤350000*n^(2*c), Rotor.Terminal.First y t) ∧
      ∀t, Rotor.Terminal.First y t → Rule30.run y t (-8953)=Balanced.compute x a us j := by
  let f := Balanced.expand x us j
  have k : 2^Two.Barrington.rank f≤n^c :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (Balanced.expand_rank x us j)) h
  obtain ⟨b,d⟩ := polynomial f n c k
  refine ⟨wire f,top f,?_⟩
  intro a
  have e : (fun z => load a (wire f z))=board f a := funext (projects f a)
  dsimp only
  rw [e]
  obtain ⟨t,l,g⟩ := existsAnswer f a
  exact ⟨fun z h => (projects f a z).trans (blank f a z (by omega)), ⟨t,Nat.le_trans l d,g⟩,
    fun u q => (read f a u q).trans (Balanced.expand_correct _ _ _ _)⟩

end Rule30.Complexity.Positive.Receiver
