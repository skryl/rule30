import Rule30.BobbinLogicBranchAbelian
import Rule30.BobbinLogicAffineFive

/-! The commutative signature consists of the root shift (the number
of 3s) and the mass (the number of child highs), both modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (rep)
set_option Elab.async false

abbrev jump := Affine.totalOf Affine.jump
abbrev weight := Affine.totalOf Affine.mass

def Match (u v : Tape) := jump u=jump v ∧ weight u=weight v

def standard (d m : Digit) := rep [3] d.val ++ rep [0] m.val

theorem joinJump (a b : Tape) : jump (a++b)=jump a + jump b := Affine.join ..
theorem joinWeight (a b : Tape) : weight (a++b)=weight a + weight b := Affine.join ..

variable {n : Nat} {R : Rel}

theorem joinCopies (h : Valid n R) (p : Abelian R) (u : Tape) (a b : Digit) :
    R (rep u a.val++rep u b.val) (rep u (a+b).val) := by
  rw [←Action.rep.add]
  have f : a.val+b.val=(a+b).val ∨ a.val+b.val=5+(a+b).val :=
    (show ∀x y : Digit,x.val+y.val=(x+y).val ∨ x.val+y.val=5+(x+y).val by decide) a b
  rcases f with e|e
  · rw [e];exact h.refl _
  rw [e,Action.rep.add]
  exact h.right (powerFive n R h p u) _

theorem joinStandard (h : Valid n R) (p : Abelian R) (a b x y : Digit) :
    R (standard a b++standard x y) (standard (a+x) (b+y)) := by
  have e := h.left (rep [3] a.val) (h.right (p (rep [0] b.val) (rep [3] x.val)) (rep [0] y.val))
  have f := h.both (joinCopies h p [3] a x) (joinCopies h p [0] b y)
  simp only [List.append_assoc] at e f
  simpa only [standard,List.append_assoc] using h.trans e f

theorem reduce (h : Valid n R) (p : Abelian R) (w : Tape) :
    R w (standard (jump w) (weight w)) := by
  induction w with
  | nil => exact h.refl _
  | cons r w ih =>
    have e := simplify h (p [0] [3]) r
    rw [(show ∀i : Digit,normal i=standard (jump [i]) (weight [i]) by decide) r] at e
    change R ([r]++w) (standard (jump ([r]++w)) (weight ([r]++w)))
    rw [joinJump,joinWeight]
    exact h.trans (h.both e ih) (joinStandard h p ..)

theorem matchLocal {u v : Tape} (a : Match u v) (n : Nat) (i : Digit) :
    Local n (Same n) i u v := by
  have h := localValid (sameValid n) i
  have p := abelian h (isolate n i)
  have e := reduce h p u
  rw [a.1,a.2] at e
  exact h.trans e (h.sym (reduce h p v))

/-- Independent simultaneous substitution on all five branches.
The witness is quiet and invisible in every abelian quotient. -/
theorem changeAll (n : Nat) (f g : Digit → Tape) (p : ∀i,Match (f i) (g i)) :
    ∃w,Quiet w ∧ Null n w ∧ ∀i,Same n (sec w i++f i) (g i) :=
  all (sameValid n) f g (fun i => matchLocal (p i) _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
