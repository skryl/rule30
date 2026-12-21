import Rule30.GridRevisitMajorityHigherShiftStoreTurnLoop

/-!
Every ninth stationary site receives the same sequence of Boolean
operations. Changing one generated input there has a permanent effect
on the higher digit exactly when the arriving lower digit is zero.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Fan (Data Loaded feed Supply)
open LampStop.Borrow (Reads first_part)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

def signal (a b : Bool) : Nat → Bool
  | 0 => a
  | 1 => true
  | 2 => a
  | 3 => !a
  | 4 => false
  | 5 => !(a ^^ b)
  | 6 => true
  | 7 => b
  | 8 => !(a && b)
  | 9 => a || b
  | _ => a || !b

def Observed (r : Data) (v : List Digit) (j i : Nat) (b : Bool) :=
  j+i<(feed r (v.take i)).width ∧ (feed r (v.take i)).bits.testBit (j+i)=b
instance (r : Data) (v : List Digit) (j i : Nat) (b : Bool) :
    Decidable (Observed r v j i b) := by unfold Observed;infer_instance

theorem early : ∀(a b : Bool) (i : Fin 7),
    Observed (pair a b) start 1 i.val (signal a b i.val) := by decide +kernel
theorem late : ∀(a b : Bool) (i : Fin 4),
    Observed (gate a b b) close 4 i.val (signal a b (7+i.val)) := by decide +kernel

variable {x y : Row} {p : Int} {a b c : Bool} {f : Tape} {n : Nat}

theorem observe {r : Data} {v : List Digit} {j i : Nat}
    (h : Loaded x p r) (a : Reads x (p-1) 0 v) (e : i≤v.length)
    (g : Observed r v j i b) : run x i (p+j)=b := by
  have z : Reads x (p-1) 0 (v.take i++v.drop i) := by rw [List.take_append_drop];exact a
  have d := Fan.evolve h (first_part z) _ g.1
  rw [List.length_take,Nat.min_eq_left e,show p-↑i+↑(j+i:Nat)=p+j by omega,g.2] at d
  exact d

theorem State.read (h : State x p a b (stage f)) (i : Nat) (l : i<11) :
    run x i (p+1)=signal a b i := by
  by_cases e : i<7
  · have d : Supply x p start (Fan.across edge (Fan.prepend four f)) := h.stock
    exact observe h.data d.first (by rw [times.1];omega) (early a b ⟨i,e⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have g := observe h.enter.data h.enter.stock.first
    (by rw [times.2.2];show k≤6;omega) (late a b ⟨k,by omega⟩)
  rw [←run_add,show p-3+↑(4:Nat)=p+1 by omega] at g
  exact g

theorem Live.watch (h : Live x p n) (k i : Nat) (l : i<11) :
    run x (13*k+i) (p-9*k+1)=signal ((n+k).testBit 0) ((n+k).testBit 1) i := by
  have e := h.every k
  rw [Live,unroll] at e
  rw [run_add]
  exact e.read i l

theorem together (h : State x p a b supply) (g : State y p a c supply) (k : Nat) :
    (run x (13*k) (p-9*k+6) ^^ run y (13*k) (p-9*k+6))=(b ^^ c) := by
  induction k generalizing x y p a b c with
  | zero =>
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,h.bits.2,g.bits.2]
  | succ k ih =>
    rw [unroll] at h g
    have u := ih h.advance g.advance
    rw [←run_add,←run_add,show 13+13*k=13*(k+1) by omega,
      show p-9-9*k+6=p-9*↑(k+1:Nat)+6 by omega] at u
    rw [u]
    cases a <;> cases b <;> cases c <;> rfl

def toggle (x : Row) (j : Int) := HiddenTile.Relay.put x j (!x j)

theorem Ready.effect (h : Ready x p a b b supply) (m : Nat) :
    (run (toggle x (p+4)) (6+13*m) (p-9*m) ^^ run x (6+13*m) (p-9*m))=(!a) := by
  have d := together (h.change (!b)).finish h.finish m
  rw [←run_add,←run_add,show p-6-9*m+6=p-9*m by omega] at d
  rw [toggle,h.bits.2.2.2.1]
  rw [show HiddenTile.Relay.put x (p+4) (!b)=Turn.change x p (!b) by rfl,d]
  cases a <;> cases b <;> rfl

theorem Live.control (h : Live x p n) (k m : Nat) :
    (run (toggle (run x (13*k+7)) (p-9*k+1)) (6+13*m) (p-9*k-3-9*m) ^^
      run x (13*k+13+13*m) (p-9*k-3-9*m))=(!((n+k).testBit 0)) := by
  have e := (h.visit k).effect m
  rw [←run_add,show 13*k+7+(6+13*m)=13*k+13+13*m by omega,
    show p-9*k-3+4=p-9*k+1 by omega] at e
  exact e

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
