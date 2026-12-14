import Rule30.TransitRouterRun

/-!
Between gates the program bit can be recovered by an affine function
of D and Q. This also specifies exactly when a change to D alone at a
crossing affects the pulse. The two logical inputs are independent.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel

variable (s : Base)

private theorem reduce (f : Nat → Bool) (p t : Nat) (h : ∀ t, f (t+p)=f t) :
    f t=f (t%p) := by
  have z (k : Nat) : f (p*k+t%p)=f (t%p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,show p*k+p+t%p=p*k+t%p+p by omega,h,ih]
  simpa only [Nat.div_add_mod] using z (t/p)

theorem wait_at : s.Slot s.wait := by
  have a : s.wait%s.p=s.r%s.p := by
    rw [s.residue false,stage]
    split
    · rw [Nat.add_mod_right]
    rfl
  rw [Slot,reduce s.delta s.p s.wait s.delta_same,reduce s.u s.p s.wait s.u_same,
    a,← reduce s.delta s.p s.r s.delta_same,← reduce s.u s.p s.r s.u_same]
  exact s.found.2

def tag (t : Nat) (x : Row) :=
  x s.q ^^ s.bit t ^^ ((x s.j ^^ s.d t) && s.delta t) ^^ s.bit s.wait

theorem literal (x : Row) (h : Matches x (frame s.e.seed s.wait) s.j) :
    x (s.j+1)=false ∧ x s.q=s.tag s.wait x := by
  refine ⟨(h _ (by omega)).trans s.wait_at.2,?_⟩
  simp [tag,s.wait_at.1]

theorem periodic (t : Nat) (x : Row) : s.tag (t+s.p) x=s.tag t x := by
  rw [tag,tag,s.delta_same,s.d_flip,delta]
  exact (show ∀ a b c d u v : Bool,
    (a ^^ b ^^ ((c ^^ !d) && (u ^^ b)) ^^ v)=
      (a ^^ u ^^ ((c ^^ d) && (u ^^ b)) ^^ v) by decide) _ _ _ _ _ _

theorem one {x : Row} {t : Nat} (h : Matches x (frame s.e.seed t) s.j) :
    s.tag (t+1) (frame x 1)=s.tag t x := by
  have a := h.polar 1
  rw [← add] at a
  change (frame x 1 s.j ^^ s.d (t+1))=(x s.j ^^ s.d t) at a
  have c : frame x 1 s.q=(x s.q ^^ (x s.j || s.u t)) := by
    have y := update x 0 s.q
    rw [origin,show s.q+1=s.j by unfold q;omega,show s.q+2=s.j+1 by unfold q;omega,
      h (s.j+1) (by omega)] at y
    exact y
  rw [tag,tag,a,c,s.delta_step,s.bit_step]
  exact (show ∀ a b c d r u v : Bool,
    (a ^^ (b || c) ^^ (d ^^ (r || c)) ^^ ((b ^^ r) && (u ^^ !c)) ^^ v)=
      (a ^^ d ^^ ((b ^^ r) && u) ^^ v) by decide) _ _ _ _ _ _ _

theorem retained {x : Row} {t : Nat} (h : Matches x (frame s.e.seed t) s.j) (k : Nat) :
    s.tag (t+k) (frame x k)=s.tag t x := by
  induction k with
  | zero => rw [Nat.add_zero,origin]
  | succ k ih =>
    have a := h.time k
    rw [← add] at a
    rw [← Nat.add_assoc,add x k,s.one a,ih]

def Contact (x : Row) := Matches x (frame s.e.seed s.c) s.j

def offset := s.wait-s.c

theorem now : s.c+s.offset=s.wait := Nat.add_sub_of_le s.timely.1

namespace Contact
variable {s} {x : Row}

theorem transfer (h : s.Contact x) :
    let y := frame x s.offset
    y (s.j+1)=false ∧ y s.j=(x s.j ^^ s.polarity) ∧ y s.q=s.tag s.c x ∧
      frame y 1 s.q=(s.tag s.c x ^^ (x s.j ^^ s.polarity)) := by
  have v := Matches.time h s.offset
  have q := Matches.polar h s.offset
  have k := s.retained h s.offset
  rw [← add,s.now] at v q
  rw [s.now] at k
  have z := s.literal _ v
  have b := z.2.trans k
  have d : frame x s.offset s.j=(x s.j ^^ s.polarity) :=
    (show ∀ a b c d : Bool, (a ^^ b)=(c ^^ d) → a=(c ^^ (d ^^ b)) by decide)
    _ _ _ _ q
  exact ⟨z.1,d,b,by rw [s.gate _ z.1,b,d]⟩

theorem restored (h : s.Contact x) :
    let z := frame x s.p
    s.Contact z ∧ z s.j= !x s.j ∧ z s.q=(x s.q ^^ s.delta s.c) ∧
      s.tag s.c z=s.tag s.c x := by
  have v := Matches.time h s.p
  have w := Matches.polar h s.p
  have k := s.retained h s.p
  rw [← add] at v w
  rw [s.periodic] at k
  have a : s.Contact (frame x s.p) :=
    Matches.join v ((Junction.rays s.e).shift s.i s.c).2
  rw [show frame s.e.seed (s.c+s.p) s.j=_ from s.d_flip _] at w
  have d : frame x s.p s.j= !x s.j :=
    (show ∀ a b c : Bool, (a ^^ !c)=(b ^^ c) → a= !b by decide) _ _ _ w
  refine ⟨a,d,?_,k⟩
  rw [tag,tag,d] at k
  exact (show ∀ a b c d u v r : Bool,
    (a ^^ b ^^ ((!c ^^ d) && u) ^^ v)=(r ^^ b ^^ ((c ^^ d) && u) ^^ v) →
      a=(r ^^ u) by decide) _ _ _ _ _ _ _ k

end Contact
end Rule30.Transit.Router.Base
