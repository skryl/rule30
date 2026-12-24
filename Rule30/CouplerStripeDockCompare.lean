import Rule30.CouplerStripeDockProgram

/-! The receiver and west can be fixed before two arbitrary
addresses are chosen. Their minimum gives the first special turn,
and their order controls the value that the count will carry. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def code (r : Bits) (N a b : Nat) : Code :=
  fun j => if j=0 then r else (decide (j=N*a+2),decide (j=N*b+2))

def cmp (r : Bits) (m N a b : Nat) := field (code r N a b) m

variable {r : Bits} {m N : Nat}

theorem inputs (r : Bits) (N a b : Nat) :
    Relay.Inputs (code r N a b) 0 (N*a) (N*b) := by
  intro j _
  rw [Relay.tail,code,if_neg (by omega),Duplex.pair]
  simp;omega

private theorem low {a b : Nat} (p : 0<N) :
    decide (N*a≤N*b)=decide (a≤b) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h p, Nat.mul_le_mul_left _⟩

theorem first (h : Period r m N) (a b : Nat) :
    First (Relay.tail (code r N a b) 0) (slot N (min a b)) ∧
    code r N a b (0+1+slot N (min a b))=(decide (a≤b),decide (b≤a)) := by
  have e := (inputs r N a b).arrival
  have c : min (N*a) (N*b)=N*min a b := by
    by_cases u : a≤b
    · rw [Nat.min_eq_left u,Nat.min_eq_left (Nat.mul_le_mul_left _ u)]
    rw [Nat.min_eq_right (by omega : b≤a),Nat.min_eq_right (Nat.mul_le_mul_left _ (by omega))]
  rw [Relay.index,c,Duplex.order,low h.1,low h.1] at e
  exact e

theorem above (r : Bits) (N a b : Nat) :
    bounded (code r N a b) (N*max a b+2) := by
  have p := Nat.mul_le_mul_left N (Nat.le_max_left a b)
  have q := Nat.mul_le_mul_left N (Nat.le_max_right a b)
  intro i l
  rw [code,if_neg (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]

theorem compare (h : Period r m N) (a b : Nat) :
    Program (cmp r m N a b) m N (min a b) (N*max a b+2) r
      (decide (a≤b),decide (b≤a)) := by
  obtain ⟨f,e⟩ := first h a b
  have g := runProgram (above r N a b) f
    (show Period (code r N a b 0) m N from h)
  rw [e] at g
  exact g

theorem pins (h : Period r m N) (a b j : Nat) :
    let x := cmp r m N a b
    x (remote m (N*j))=decide (j=a) ∧ x (remote m (N*j)+1)=decide (j=b) := by
  have u := literal (code r N a b) m (N*j+2)
  have g (v : Nat) : decide (N*j+2=N*v+2)=decide (j=v) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,Nat.add_right_cancel_iff]
    exact ⟨fun x => Nat.eq_of_mul_eq_mul_left h.1 x,fun x => by rw [x]⟩
  dsimp only at u
  rw [code,if_neg (by omega),g,g] at u
  exact u

end Rule30.WriteChain.Dock
