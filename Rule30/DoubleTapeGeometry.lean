import Rule30.CompassProbe

/-! Two spatial magnitudes on the period-101 stock. The left tape is a
clear interval ending in one two-command junction. It depends only on
the first number. The independent right marker needs no zero schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

def tape (a : Nat) : Program := fun i => decide (i=9*a ∨ i=9*a+1)
def amount (b : Nat) := 9*b+12
def launch (a b : Nat) := seed (tape a) (amount b)
def hub (a : Nat) := base (9*a+1)
def date (a k : Nat) := 7380*a+820+2020*k
def reader (a k : Nat) := hub a + 2624 + 2020*k
def gateSite (a k : Nat) := hub a + 2810 + 2020*k

/-- Each counter is a gap followed by a literal departure from the
background. Both flags are active low. -/
def LeftGap (x : Row) (j : Int) (a : Nat) :=
  (∀ i : Nat, i<8460*a → x (j-1-i)=stock 0 (-1-i)) ∧
    x (j-1-8460*a)=(!stock 0 (-1-8460*a))

def RightGap (x : Row) (j : Int) (b : Nat) :=
  (∀ i : Nat, i<1818*b → x (j+i)=bit (93+i)) ∧ x (j+1818*b)=false

variable {x : Row} {a b i n : Nat} {j : Int}

theorem LeftGap.test (h : LeftGap x j a) : x (j-1)=decide (a≠0) := by
  by_cases z : a=0
  · simpa [z,show stock 0 (-1)=true by decide] using h.2
  rw [decide_eq_true z]
  simpa using (h.1 0 (by omega)).trans (by decide : stock 0 (-1-↑(0:Nat))=true)

theorem RightGap.test (h : RightGap x j b) : x j=decide (b≠0) := by
  by_cases z : b=0
  · simpa [z] using h.2
  rw [decide_eq_true z]
  simpa using (h.1 0 (by omega)).trans (by decide : bit (93+↑(0:Nat))=true)

theorem ends (a : Nat) : Ends (tape a) (9*a+2) := by
  intro i hi
  exact decide_eq_false (by omega)

/-- Left and right operands are loaded independently. The tails have
the same phase for every pair of inputs. -/
theorem independent (a b u v : Nat) :
    (∀ i<0, launch a b i=launch a v i) ∧
    (∀ i≥0, launch a b i=launch u b i) ∧
    (∀ i< (-20620:Int)*↑(9*a+2:Nat), launch a b i=stock 0 i) ∧
    (∀ i≥gap (amount b)+31, launch a b i=false) := by
  refine ⟨seed.left _ _ _,?_,fixed (ends a) _,seed.right _ _⟩
  intro i hi
  simp only [launch,seed,if_neg (by omega : ¬i<0)]

/-- Across one block of the inverse preparation, a first discrepancy
keeps its offset. The magnitude is directly visible in the physical row. -/
private theorem transport {p : Program} (d : Nat)
    (h : ∀ k≤d, material p (i+1) k=(stock 0 (-1-k) ^^ decide (k=d))) :
    ∀ k≤d, ∀ t≤820,
      supply p i (k+2) t=(stock t (-941-k) ^^ decide (k=d)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk t ht
    have upper (j : Nat) (lt : j<k+2) (s : Nat) (le : s≤820) :
        supply p i j s=stock s (-939-j) := by
      match j with
      | 0 => rw [supply];rfl
      | 1 => rw [supply];rfl
      | j+2 =>
        rw [ih j (by omega) (by omega) s le,decide_eq_false (by omega : ¬j=d),
          Bool.xor_false,show (-941:Int)-j= -939-↑(j+2:Nat) by omega]
    have back (r : Nat) (le : r≤820) :
        supply p i (k+2) (820-r)=(stock (820-r) (-941-k) ^^ decide (k=d)) := by
      induction r with
      | zero =>
        rw [Nat.sub_zero,supply.target,h k hk,stock,stock]
        have e : bit (95+(-1-k)+11*↑(0:Nat))=bit (95+(-941-k)+11*↑(820:Nat)) :=
          bit.same (by omega)
        rw [e]
      | succ r prev =>
        have z := prev (by omega)
        rw [show 820-r=820-(r+1)+1 by omega,supply.next _ _ _ (by omega),stock.next,
          upper (k+1) (by omega) _ (by omega),upper k (by omega) _ (by omega),
          show (-941:Int)-k+1= -939-↑(k+1:Nat) by omega,
          show (-941:Int)-k+2= -939-k by omega] at z
        exact Bool.xor_left_inj.mp (z.trans (Bool.xor_right_comm ..))
    simpa [Nat.sub_sub_self ht] using back (820-t) (by omega)

/-- The left gap has exactly 940 sites per remaining Compass round.
Only its endpoint is read as the command. -/
theorem boundary (a i : Nat) (le : i≤9*a) :
    ∀ k≤940*(9*a-i), material (tape a) i k =
      (stock 0 (-1-k) ^^ decide (k=940*(9*a-i))) := by
  generalize eq : 9*a-i=n
  induction n generalizing i with
  | zero =>
    intro k hk
    rw [show k=0 by omega,material,if_pos (by decide),card,
      show tape a i=true from decide_eq_true (by omega)]
    rfl
  | succ n ih =>
    have h := ih (i+1) (by omega) (by omega)
    intro k hk
    rw [material]
    split
    · rw [card,show tape a i=false from decide_eq_false (by omega),
        decide_eq_false (show ¬k=940*(n+1) by omega),Bool.false_and]
    rename_i ge
    rw [transport (i:=i) (940*n) h (k-940) (by omega) 0 (by decide),
      show (-941:Int)-↑(k-940:Nat)= -1-k by omega]
    exact congrArg (stock 0 (-1-k) ^^ ·) (decide_eq_decide.mpr (by omega))

theorem increase (a b i : Nat) (hi : i≤9*a) :
    count (tape a) (amount b) i=amount b+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count,ih (by omega),update,show tape a i=false from decide_eq_false (by omega),
      if_neg (by decide),if_neg (by unfold amount;omega),Nat.add_assoc]

theorem emptied (a b : Nat) : count (tape a) (amount b) (9*a+1)=0 := by
  rw [count,increase _ _ _ (by omega),update,
    show tape a (9*a)=true from decide_eq_true (by omega),if_pos rfl,
    if_neg (by unfold amount;omega)]

theorem restarted (a b : Nat) : count (tape a) (amount b) (9*a+2)=1 := by
  rw [count,emptied,update,show tape a (9*a+1)=true from decide_eq_true (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
