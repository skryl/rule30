import Rule30.DoubleTapeDispatchRing

/-! A single east-facing marker on the period-101 stock. Its
first departure is at site 99+101*c. No cells beyond the five
head cells are prescribed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
open Ruler Routing.Op Two.Feedback.Five
set_option Elab.async false

def base (c : Nat) : Int := 96+101*c
def mark (c : Nat) : Int := base c+3
def Data (x : Row) (c : Nat) :=
  (∀ j, 0≤j → j<base c → x j=stock 0 j) ∧ Head .right x (base c)
def load (y : Row) (c : Nat) (tail : Row) : Row := fun i =>
  if i<0 then y i else if i<base c then stock 0 i else
    if i<base c+5 then (17:Nat).testBit (i-base c).toNat else tail i
def source (x : Row) : Row := fun j => if j<0 then stock 0 j else x j

variable {x y : Row} {b : Int} {c n t : Nat}

theorem base.pos (c : Nat) : 0≤base c := by unfold base;omega

theorem head (f : Fits x b 5 17) : Head .right x b :=
  ⟨f,0,by decide,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem load.ready (y : Row) (c : Nat) (tail : Row) :
    LeftEq (load y c tail) y ∧ Data (load y c tail) c := by
  refine ⟨fun _ lo => if_pos lo,?_,head ?_⟩
  · intro j lo hi
    rw [load,if_neg (by omega),if_pos hi]
  intro i hi
  have := base.pos c
  rw [load,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (base c+↑i-base c).toNat=i by omega]

theorem Data.lane (d : Data x c) (a : LeftEq x (stock 0)) : Lane .right x 0 (base c) := by
  refine ⟨?_,d.2,?_⟩
  · unfold Aligned base
    rw [show Form.right.phase=90 by rfl]
    omega
  intro j hi
  rw [Bool.false_and,Bool.xor_false]
  by_cases lo : j<0
  · exact a _ lo
  exact d.1 _ (by omega) hi

theorem source.high (x : Row) (j : Int) (lo : 0≤j) : source x j=x j := if_neg (by omega)

theorem Data.filled (d : Data x c) : Lane .right (source x) 0 (base c) := by
  apply Data.lane _ (fun _ hi => if_pos hi)
  refine ⟨fun j lo hi => (source.high _ _ lo).trans (d.1 j lo hi),head ?_⟩
  intro i hi
  exact (source.high x _ (by have := base.pos c;omega)).trans (d.2.1 i hi)

theorem Data.read (d : Data x c) : x 99=decide (c≠0) ∧ x 100=true := by
  by_cases z : c=0
  · subst c
    exact ⟨(d.2.1 3 (by decide)).trans (by decide),(d.2.1 4 (by decide)).trans (by decide)⟩
  rw [d.1 99 (by decide) (by unfold base;omega),d.1 100 (by decide) (by unfold base;omega),
    decide_eq_true z]
  decide

def First (x : Row) (t : Nat) (b : Int) :=
  (∀ i<b, x i=stock t i) ∧ x b≠stock t b

theorem lane.first (h : Lane .right x t b) : First x t (b+3) := by
  have e := h.1
  change (95+b+11*t)%101=90 at e
  have eq (i : Nat) : stock t (b+i)=bit (90+i) := by
    rw [stock]
    exact bit.same (by omega)
  constructor
  · intro j hi
    by_cases lt : j<b
    · exact h.early j lt
    have u := h.2.1.1 (j-b).toNat (by change _<5;omega)
    rw [show b+↑(j-b).toNat=j by omega] at u
    rw [u,show j=b+↑(j-b).toNat by omega,eq,show (b+↑(j-b).toNat-b).toNat=(j-b).toNat by omega]
    have f (i : Fin 3) : Form.right.word.testBit i.val=bit (90+i.val) := by decide +revert +kernel
    exact f ⟨(j-b).toNat,by omega⟩
  rw [show b+3=b+↑(3:Nat) by omega,h.2.1.1 3 (by decide),eq]
  decide

theorem First.future (h : First x t b) (k : Nat) (i : Int) (lt : i+2*k<b) :
    frame x k i=stock (t+k) i := by
  rw [←phase]
  exact light_cone (fun _ _ _ => h.1 _ (by omega))

theorem First.bound (h : First x t b) {k : Nat} {a : Int}
    (u : First (frame x k) (t+k) a) : b≤a+2*k := by
  exact Int.le_of_not_gt (fun l => u.2 (h.future _ _ l))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
