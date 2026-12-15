import Rule30.DoubleRelayBalance

/-!
The calibrated signed origin. Its 35 lower cells will turn into the
alternating stationary detector input when the other head arrives.
The ordinary upper controller returns every 512 ticks.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Packet

def ink (j : Int) := decide (j%2=0)
def body : Nat := 0x75e4d9e6d784f1
def basis : Row := fun j => if j< -35 then ink j else body.testBit (j+35).toNat
def Blank (x : Row) := ∀ j≥20, x j=false
def Upper (x : Row) := ∀ j≥0, x j=(profile true).testBit j.toNat

variable {x y : Row} {t : Nat} {c : Int}

theorem front : Front basis (-35) := by
  constructor
  · intro j hj
    rw [basis,if_pos hj,ink]
    simp only [show j%2=0 ↔ (-35-j)%2=1 by omega]
  refine ⟨false,?_⟩
  intro i hi
  rw [basis,if_neg (by omega),show ((-35:Int)+↑i+35).toNat=i by omega]
  have p : ∀ k : Fin 10, (tag false).testBit k.val=body.testBit k.val := by decide +kernel
  exact p ⟨i,hi⟩

theorem upper : Upper basis := by
  intro j hj
  have s : body=(profile true <<< 35) ||| 0x1e6d784f1 := rfl
  have z : Nat.testBit 0x1e6d784f1 (j+35).toNat=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 0x1e6d784f1<2^35 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [basis,if_neg (by omega),s,Nat.testBit_or,z,Bool.or_false,Nat.testBit_shiftLeft,
      decide_eq_true (by omega),Bool.true_and,show (j+35).toNat-35=j.toNat by omega]

theorem fields (a b : Bool) (j : Int) (hj : 0≤j) :
    (word true a b).testBit (j+2).toNat=(profile true).testBit j.toNat := by
  have v : word true a b=(profile true <<< 2) ||| (b.toNat+2*a.toNat) := by
    cases a <;> cases b <;> rfl
  have z : (b.toNat+2*a.toNat).testBit (j+2).toNat=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show b.toNat+2*a.toNat<2^2 by cases a <;> cases b <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [v,Nat.testBit_or,z,Bool.or_false,Nat.testBit_shiftLeft,
      decide_eq_true (by omega),Bool.true_and,show (j+2).toNat-2=j.toNat by omega]

theorem Upper.code (h : Upper x) : Code x true (low x) (high x) := by
  intro j hj
  rcases (show j= -1 ∨ j= -2 ∨ 0≤j by omega) with rfl | rfl | e
  · change low x=_
    cases low x <;> cases high x <;> rfl
  · change high x=_
    cases low x <;> cases high x <;> rfl
  rw [h _ e,fields _ _ _ e]

theorem Upper.blank (h : Upper x) : Blank x := h.code.blank

theorem Upper.cycle (h : Upper x) : Upper (frame x 512) := by
  intro j hj
  rw [pair,h.code.step.step j (by omega)]
  exact fields _ _ _ hj

theorem Upper.many (h : Upper x) (n : Nat) : Upper (frame x (512*n)) := by
  induction n with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.cycle

theorem reflect (a : Blank x) (b : Blank y)
    (p : ∀ j≥c, frame x t j=frame y t j) : ∀ j≥c, x j=y j := by
  intro j hj
  induction e : (20-j).toNat using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases z : 20≤j
    · rw [a _ z,b _ z]
    have g := Routing.Op.edge x y t (j+t) (fun i hi => ih _ (by omega) i (by omega) rfl)
    rw [Int.add_sub_cancel] at g
    change (frame x t j ^^ frame y t j)=(x j ^^ y j) at g
    rw [p _ hj] at g
    simpa using g.symm

theorem Upper.earlier (h : Upper (frame x 512)) (b : Blank x) : Upper x := by
  have g := upper.cycle
  intro j hj
  rw [reflect (t:=512) b upper.blank (fun i hi => (h i hi).trans (g i hi).symm) j hj,upper _ hj]

theorem Front.past (h : Front (frame x t) c) : Front x (c-3*(t:Int)) := by
  induction t generalizing c with
  | zero => simpa [Ruler.origin] using h
  | succ t ih =>
    rw [Ruler.add] at h
    rw [show c-3*↑(t+1:Nat)=c-3-3*(t:Int) by omega]
    exact ih h.backward

theorem free (t : Nat) (e : frame basis (512*t)=basis) : t=0 := by
  by_cases a : t=0
  · exact a
  have g : Front (frame basis (512*t)) (-35) := e.symm ▸ front
  have p := g.past.one
  rw [front.west _ (by omega),decide_eq_false (by omega)] at p
  contradiction

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
