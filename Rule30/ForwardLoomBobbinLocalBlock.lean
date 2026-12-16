import Rule30.ForwardLoomBobbinLocalReturn

/-! Join returning blocks without increasing the settling time. A
moving cut stays inside the block in which it starts. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
set_option Elab.async false

structure Block (k : Nat) (s t w : Tape) : Prop where
  base : Carrier s w
  pass : act w s=t
  bound : ∀x : Tape, x <+: w → below (below x (rep s k)) s=below x (rep s k)

variable {k : Nat} {s t v w x y z : Tape}

theorem block (c : Carrier s w) (a : act w s=t) (l : w.length≤k) : Block k s t w := by
  refine ⟨c,a,?_⟩
  intro x e
  have h := c.still e
  have d := (stayed h (k-w.length)).1
  rw [←Action.below.append,←rep.add,Nat.add_sub_of_le l] at d
  rw [d]
  exact h

theorem Block.join (a : Block k s t x) (b : Block k t v y) : Block k s v (x++y) := by
  have g := b.base
  rw [←a.pass] at g
  refine ⟨a.base.join g,by rw [Action.append,a.pass,b.pass],?_⟩
  rintro u ⟨r,e⟩
  rcases List.append_eq_append_iff.mp e with ⟨q,h,_⟩|⟨q,h,l⟩
  · exact a.bound u ⟨q,h.symm⟩
  rw [h,below.product,(stayed a.base.home k).1,(stayed a.base.home k).2,a.pass,
    below.product,a.base.home,a.pass,b.bound q ⟨r,l.symm⟩]

theorem Block.copies (a : Block k s s w) (n : Nat) : Block k s s (rep w (n+1)) := by
  induction n with
  | zero =>
    rw [rep,rep,List.append_nil]
    exact a
  | succ n ih => exact a.join ih

theorem Block.period {p : Digit} (c : Block k s t w) (a : p::t=s++[p])
    (e : x++y=w) (h : Held (act x (rep s (k+4))) z) :
    turns ⟨p,x++z++y⟩ (s.length*(k+4))=turns ⟨p,x++z++y⟩ (s.length*(k+3)) :=
  returns e c.base (by rw [c.pass,a]) k (c.bound x ⟨y,e⟩) h

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
