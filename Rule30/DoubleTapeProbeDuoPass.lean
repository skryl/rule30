import Rule30.DoubleTapeProbeDuoCost

/-! A second protocol never edits the direction pin. Instead of
reversal, after measuring for two periods it pays C minus the
stride for a requested nonzero debit. The program and timing
remain external. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

namespace Pass

variable {Q : Type} {c : Two.Config Q} {u : Control Q} {s : Store} {x y B : Nat}

def debit (s : Store) (a : Nat) :=
  put s (advance (observe s.mem (size s)) (capacity s-a))

def lower (s : Store) := if isXZero s then pause s else debit s 1
def upper (s : Store) := if isYZero s then pause s else debit s (base s)

def command (s : Store) : Two.Instr Q → Store
  | .incX _ => incX s
  | .incY _ => incY s
  | .decX .. => lower s
  | .decY .. => upper s
  | .halt => pause s

def act (p : Q → Two.Instr Q) (u : Control Q) : Control Q :=
  ⟨branch u.pc u.data (p u.pc),command u.data (p u.pc)⟩

def execute (p : Q → Two.Instr Q) (c : Two.Config Q) :=
  iterateSource (act p) (encode c)

theorem debit.value (h : Holds s x y) (p : pin s.mem=true)
    (a : Nat) (l : a≤x+base s*y) :
    Valid (debit s a).mem ∧
    value (debit s a).mem (size s)=x+base s*y-a := by
  obtain ⟨g,q,v⟩ := observe.ready h.valid (size s)
  have lt := fits s h.small h.short
  refine ⟨g.after _,?_⟩
  change Mirror.value (advance (observe s.mem (size s)) (capacity s-a)) (size s)=_
  rw [forward (k:=size s) (n:=capacity s-a) g (q.trans p) (Nat.sub_le ..),v,h.total,
    ←show capacity s=radix (size s) from rfl,if_neg (by omega)]
  omega

theorem lower.main (h : Holds s x y) (p : pin s.mem=true) :
    Holds (lower s) (x-1) y := by
  rw [lower]
  split
  next e => rw [show x-1=x by have := h.xzero.mp e;omega];exact h.pause
  next e =>
    have a : x≠0 := fun f => e (h.xzero.mpr f)
    obtain ⟨g,v⟩ := debit.value h p 1 (by omega)
    refine ⟨g,Nat.lt_of_le_of_lt (Nat.sub_le ..) h.small,h.short,v.trans ?_⟩
    change _=x-1+base s*y
    omega

theorem upper.main (h : Holds s x y) (p : pin s.mem=true) :
    Holds (upper s) x (y-1) := by
  rw [upper]
  split
  next e => rw [show y-1=y by have := h.yzero.mp e;omega];exact h.pause
  next e =>
    have a : y≠0 := fun f => e (h.yzero.mpr f)
    have l := Nat.le_mul_of_pos_right (base s) (by omega : 0<y)
    obtain ⟨g,v⟩ := debit.value h p (base s) (by omega)
    refine ⟨g,h.small,Nat.lt_of_le_of_lt (Nat.sub_le ..) h.short,v.trans ?_⟩
    change _=x+base s*(y-1)
    rw [Nat.mul_sub,Nat.mul_one]
    omega

theorem transfer (a : Matches u c) (l : pin u.data.mem=true) (p : Q → Two.Instr Q) :
    Matches (act p u) (Two.step p c) := by
  obtain ⟨q,r⟩ := a
  rw [act,Two.step,q]
  cases p c.pc with
  | incX t => exact ⟨rfl,r.plusX⟩
  | incY t => exact ⟨rfl,r.plusY⟩
  | decX n z =>
    simp only [branch,r.xzero]
    split
    next e => exact ⟨rfl,by simpa only [command,e,Nat.zero_sub] using lower.main r l⟩
    exact ⟨rfl,lower.main r l⟩
  | decY n z =>
    simp only [branch,r.yzero]
    split
    next e => exact ⟨rfl,by simpa only [command,e,Nat.zero_sub] using upper.main r l⟩
    exact ⟨rfl,upper.main r l⟩
  | halt => exact ⟨rfl,r.pause⟩

theorem limit (a : Within u c B) (i : Two.Instr Q) :
    Limited (command u.data i) (B+1) := by
  have t := a.limit.command a.spec.2 a.sized.1 a.sized.2 i
  cases i <;> rw [command]
  · exact t
  · exact t
  · rw [lower]
    split <;> exact a.limit.more
  · rw [upper]
    split <;> exact a.limit.more
  exact t

end Pass

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
