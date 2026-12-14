import Rule30.ForwardBalanceBank

/-!
At launch or one tick later, find two raw data sites whose XOR, up
to a fixed complement, will be the stored program. At every visit
the two operands have changed, although their XOR remains the same.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through)

def Place.partialLoad (s : Place) (x : Tape) (a : Bool) :=
  (s.input x (ForwardReach.replace x s.d ⟨a,false,false,false⟩)).b

def Place.bias (s : Place) (x : Tape) := s.partialLoad x false

def Place.dynamic (s : Place) (x : Tape) := s.bias x ^^ s.partialLoad x true

def Place.early (s : Place) (x : Tape) := if s.dynamic x then 0 else 1

def Place.operands (s : Place) (x z : Tape) := read (steps z (s.early x)) s.d

variable {x z : Tape} {s : Place}

theorem Place.first (s : Place) (x : Tape) (e : Through z x s.d) :
    (s.input x z).a=(z (s.d+1) ^^ (x (s.d+1) ^^ (s.input x x).a)) :=
  ForwardCarry.difference_xor (g:=⟨s.d⟩) e _

theorem Place.linear (s : Place) (x : Tape) (e : Through z x s.d) :
    (s.input x z).b=
      (z (s.d+2) ^^ (s.bias x ^^ (s.dynamic x && z (s.d+1)))) := by
  let v : Cells := ⟨z (s.d+1),false,false,false⟩
  let y := ForwardReach.replace x s.d v
  have h : Through z y (s.d+1) := by
    intro i b
    by_cases k : i=s.d+1
    · simp [y,v,ForwardReach.replace,k]
    exact (e _ (by omega)).trans ((replaced x s.d v).1 i (by omega)).symm
  have a := ForwardCarry.difference_xor (g:=⟨s.d+1⟩) h (s.load x)
  change (s.input x z).b=(z (s.d+2) ^^ (y (s.d+2) ^^ s.partialLoad x (z (s.d+1)))) at a
  have b : y (s.d+2)=false := by simp [y,v,ForwardReach.replace]
  rw [a,b,Bool.false_xor,Place.dynamic,Place.bias]
  cases z (s.d+1) <;> simp [Bool.xor_assoc]

theorem Circuit.before (h : Circuit x s) : s.early x<s.load x := by
  have := h.arm.arrival.1
  unfold Place.early Place.load
  split <;> omega

theorem Circuit.operand (h : Circuit x s) (a : Through z x s.d) :
    s.operands x z=
      ⟨z (s.d+1),z (s.d+2) ^^ ((!s.dynamic x) && z (s.d+1)),
        (s.operands x z).c⟩ := by
  have e := (h.arm.copy a).empty
  have := h.arm.range
  have p : z s.d=false := e s.d (by omega) (by omega)
  have q : z (s.d-1)=false := e _ (by omega) (by omega)
  unfold Place.operands Place.early
  cases s.dynamic x
  · simp only [Bool.false_eq_true,if_false,steps]
    rw [tick _ (by omega),p,q]
    simp [Triple.tick,read,take,cells]
  simp [steps,read,take,cells]

theorem Circuit.compute (h : Circuit x s) (e : Through z x s.d) :
    let u := s.operands x z
    (s.input x z).b=(u.a ^^ u.b ^^ s.bias x) := by
  dsimp only
  rw [s.linear x e,h.operand e]
  exact (show ∀ a b c d : Bool,
    (b ^^ (c ^^ (d && a)))=(a ^^ (b ^^ ((!d) && a)) ^^ c) by decide) _ _ _ _

theorem Circuit.new_inputs (h : Circuit x s) (e : Through z x s.d) :
    let u := s.operands x z
    let v := s.operands x (steps z s.period)
    v.a=(!u.a) ∧ v.b=(!u.b) := by
  have p := s.first x e
  have q := s.first x (h.refresh e)
  rw [h.next e,Triple.balance,p] at q
  have f : steps z s.period (s.d+1)=(!z (s.d+1)) :=
    (show ∀ a b c : Bool, (!(a ^^ c))=(b ^^ c) → b=(!a) by decide) _ _ _ q
  have a : (s.operands x (steps z s.period)).a=(!(s.operands x z).a) := by
    rw [h.operand (h.refresh e),h.operand e]
    exact f
  refine ⟨a,?_⟩
  have b := h.compute (h.refresh e)
  dsimp only at b
  have j : (s.input x (steps z s.period)).b=(s.input x z).b := by
    rw [h.next e]
    rfl
  rw [j,h.compute e,a] at b
  exact (show ∀ a b c d : Bool,
    (a ^^ b ^^ c)=((!a) ^^ d ^^ c) → d=(!b) by decide) _ _ _ _ b

end Rule30.ForwardBalance
