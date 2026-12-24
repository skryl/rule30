import Rule30.CouplerStripeHaloResult

/-! A six-periodic carrier and two sparse lanes of literal input
bits. Address zero is reserved for an empty leading slot. Both
bits of each later address can vary independently. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Bits := Bool × Bool
abbrev Code := Nat → Bits

def Active (s : Bits) := s≠(false,false)

structure First (p : Code) (k : Nat) : Prop where
  positive : 0<k
  before : ∀j<k,p j=(false,false)
  live : Active (p k)

def carrier (j : Int) := decide (j%6=2 ∨ j%6=4)
def base : Row := fun j => if j≤0 then stripe j else
  if j≤10 then Nat.testBit 0x171 (j-1).toNat else carrier (j-11)
def origin (k : Nat) : Int := 11+12*↑k
def wire (p : Code) : Row := fun i =>
  let j := i-17
  if j<0 then base i else
  if j%12=0 then (p (j/12).toNat).1 else
  if j%12=1 then (p (j/12).toNat).2 else base i

def cap (n : Nat) := 33+12*n
def plant (p : Code) (n : Nat) : Row := fun i =>
  if i≤↑(cap n) then wire p i else stripe i

theorem pins (p : Code) (k : Nat) :
    wire p (origin k+6)=(p k).1 ∧ wire p (origin k+7)=(p k).2 := by
  unfold wire origin
  dsimp only
  rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show ((11+12*↑k+6-17:Int)/12).toNat=k by omega,
    show ((11+12*↑k+7-17:Int)/12).toNat=k by omega]
  exact ⟨rfl,rfl⟩

theorem fixes (p : Code) {n k : Nat} (l : k≤n) :
    plant p n (origin k+6)=(p k).1 ∧ plant p n (origin k+7)=(p k).2 := by
  rw [plant,plant,if_pos (by unfold cap origin;omega),if_pos (by unfold cap origin;omega)]
  exact pins p k

theorem planted (p : Code) (n : Nat) : Near (plant p n) (wire p) (cap n) :=
  fun _ l => if_pos l

variable {p : Code} {k n : Nat}

theorem First.ahead (h : First p k) : Near (wire p) base (origin k+5) := by
  intro i l
  have f (a : 17≤i) : p ((i-17)/12).toNat=(false,false) :=
    h.before _ (by unfold origin at l;omega)
  unfold wire
  dsimp only
  split
  · rfl
  have z : base i=carrier (i-11) := by rw [base,if_neg (by omega),if_neg (by omega)]
  rw [f (by omega),z,carrier]
  split
  · simp <;> omega
  split
  · simp <;> omega
  rfl

private theorem western (p : Code) (n : Nat) : Near (plant p n) base 10 := by
  intro i l
  rw [planted p n _ (by unfold cap;omega),wire]
  exact if_pos (by omega)

private theorem sameWord {x y : Row} {b : Int} (h : Near x y b)
    (j : Int) (m : Nat) (l : j+↑m≤b+1) :
    Center.Reverse.word x j m=Center.Reverse.word y j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [Center.Reverse.word,Center.Reverse.word,h j (by omega),ih _ (by omega)]

theorem started (p : Code) (n : Nat) : Start (plant p n) (cap n) := by
  have w : wire p (cap n)=true := by
    unfold wire
    dsimp only
    rw [if_neg (by unfold cap;omega),if_neg (by unfold cap;omega),
      if_neg (by unfold cap;omega),base,if_neg (by unfold cap;omega),
      if_neg (by unfold cap;omega),carrier]
    simp [cap] <;> omega
  have h := western p n
  refine ⟨⟨?_,fun _ l => if_neg (by omega)⟩,alternating,by decide,?_,Or.inr ?_⟩
  · rw [planted _ _ _ (by omega),w,stripe]
    simp [cap] <;> omega
  · intro i l
    rw [h _ (by omega),base,if_pos (by omega)]
  rw [sameWord h 1 10 (by omega)]
  rfl

theorem activeForever (p : Code) (n k : Nat) :
    let x := plant p n
    ∃t i d : Nat, k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤d ∧
      Mark (run x t) i true false ∧ Mark (run x (t+2)) i false false ∧
      Span (run x t) d ∧ Span (run x (t+2)) (d+2) ∧ ¬Span (run x (t+4)) (d+4) :=
  (started p n).again k

end Rule30.WriteChain.Duplex
