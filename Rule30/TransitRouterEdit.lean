import Rule30.TransitRouterPayload

/-!
The two inputs at a crossing may be set independently. All cells
below the program site are free. A single change to the crossed
bit can also change the encoded program, which explains why the
raw two-cell sensitivity depends on the alignment.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open Junction (odd)

variable (s : Base)

def set (b d : Bool) (x : Row) : Row := fun k =>
  if s.j<k then frame s.e.seed s.c k else
  if k=s.j then d else
  if k=s.q then b ^^ s.bit s.c ^^ ((d ^^ s.d s.c) && s.delta s.c) ^^ s.bit s.wait
  else x k

theorem free (b d : Bool) (x : Row) :
    let y := s.set b d x
    s.Contact y ∧ y s.j=d ∧ s.tag s.c y=b ∧ ∀ k<s.q, y k=x k := by
  have l : s.q<s.j := by unfold q;omega
  refine ⟨fun _ u => if_pos u,by simp [set],?_,fun k u => ?_⟩
  · simp only [tag,set,if_neg (show ¬s.j<s.q by omega),if_neg (show s.q≠s.j by omega),if_neg (show ¬s.j<s.j by omega),if_pos rfl]
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ c ^^ d ^^ b ^^ c ^^ d)=a by decide) _ _ _ _
  simp [set,show ¬s.j<k by omega,show k≠s.j by omega,show k≠s.q by omega]

variable {s} {x y : Row}

theorem Contact.recurs (h : s.Contact x) (n : Nat) :
    let z := frame x (s.p*n)
    s.Contact z ∧ z s.j=(x s.j ^^ odd n) ∧ s.tag s.c z=s.tag s.c x := by
  induction n with
  | zero => simp [origin,h,odd]
  | succ n ih =>
    obtain ⟨a,b,_,d⟩ := ih.1.restored
    rw [Nat.mul_succ,add]
    refine ⟨a,?_,d.trans ih.2.2⟩
    rw [b,ih.2.1,Junction.next]
    exact (show ∀ a b : Bool, (!(a ^^ b))=(a ^^ !b) by decide) _ _

theorem Contact.command (h : s.Contact x) (n : Nat) :
    let y := frame x (s.p*n+s.offset)
    y s.j=(x s.j ^^ odd n ^^ s.polarity) ∧ y s.q=s.tag s.c x ∧
      frame y 1 s.q=(s.tag s.c x ^^ (x s.j ^^ odd n ^^ s.polarity)) := by
  have a := h.recurs n
  have b := a.1.transfer
  dsimp only at a b ⊢
  rw [a.2.1,a.2.2] at b
  rw [add]
  exact b.2

theorem Contact.compare (h : s.Contact x) (k : s.Contact y) :
    (frame x (s.offset+1) s.q ^^ frame y (s.offset+1) s.q)=
      ((x s.q ^^ y s.q) ^^ ((x s.j ^^ y s.j) && !s.delta s.c)) := by
  rw [add,add y,h.transfer.2.2.2,k.transfer.2.2.2,tag,tag]
  exact (show ∀ a b c d r v z u w : Bool,
    (a ^^ c ^^ ((b ^^ d) && r) ^^ v ^^ (b ^^ w) ^^
      (z ^^ c ^^ ((u ^^ d) && r) ^^ v ^^ (u ^^ w)))=((a ^^ z) ^^ ((b ^^ u) && !r))
    by decide) _ _ _ _ _ _ _ _ _

theorem Live.payload {b : Bool} {t : Nat} (h : s.Live b x t)
    (v : s.p ∣ s.stage b+1+t) :
    s.Contact (frame x s.c) ∧ s.tag s.c (frame x s.c)=b := by
  have a : Matches x s.e.seed s.j := h.armed v
  have m : s.Contact (frame x s.c) := a.time _
  have u := m.transfer.2.2.1
  rw [← add,s.now] at u
  exact ⟨m,u.symm.trans (h.wire v).2.2.2.2.1⟩

end Rule30.Transit.Router.Base
