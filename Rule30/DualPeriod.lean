import Rule30.TwinRelayPeriod
import Rule30.DualStream

/-!
A script of period d induces a finite-memory recurrence on the left
background. Each instruction has physical stride 70 and six forward
tail transforms use at most twelve preceding positions.
-/
namespace Rule30.Twin.Dual
open RingScan RingScan.Carry

variable {x : Tape} {r i : Nat} {p : Program}

theorem retreat_shift (h : 6≤i) (e : ∀ j,j≤i → i≤j+6 → x (j+r)=x j) :
    retreat x (i+r)=retreat x i := by
  apply Loop.back_shift _ (by omega)
  intro l _ _
  apply Loop.back_shift _ (by omega)
  intro m _ _
  apply Loop.back_shift _ (by omega)
  exact fun _ _ _ => e _ (by omega) (by omega)

theorem include_shift (h : 12≤i) (e : ∀ j,j≤i → i≤j+12 → x (j+r)=x j) :
    includeTail x (i+r)=includeTail x i := by
  unfold includeTail Loop.drop
  rw [← Nat.add_assoc]
  apply Loop.prep_shift (by omega)
  intro j a b
  rw [hand,put,put,if_neg (by omega),if_neg (by omega),
    show j+r-40=j-40+r by omega]
  apply retreat_shift (by omega)
  exact fun _ _ _ => e _ (by omega) (by omega)

theorem recur (p : Program) (d i r : Nat) (h : 82*d≤i)
    (e : ∀ j,j+70*d≤i → i≤j+82*d →
      stream (shift p d) (j+r)=stream (shift p d) j) :
    stream p (i+r)=stream p i := by
  induction d generalizing p i with
  | zero =>
    have u : shift p 0=p := by funext k;rw [shift,Nat.zero_add]
    rw [u] at e
    exact e _ (by omega) (by omega)
  | succ d ih =>
    have u : shift (tail p) d=shift p (d+1) := by
      funext k
      rw [shift,tail,shift,show d+k+1=d+1+k by omega]
    rw [show i+r=i-70+r+70 by omega,rest,show i=i-70+70 by omega,rest]
    rw [show i-70+70-70=i-70 by omega]
    apply include_shift (by omega)
    intro j hj v
    apply ih (tail p) j (by omega)
    rw [u]
    exact fun _ _ _ => e _ (by omega) (by omega)

private def pack (x : Tape) (j : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => 2*pack x j w+(x (j+w)).toNat

private theorem bounded (x : Tape) (j w : Nat) : pack x j w<2^w := by
  induction w with
  | zero => simp [pack]
  | succ w ih =>
    rw [pack,Nat.pow_succ]
    have e : (x (j+w)).toNat≤1 := by cases x (j+w) <;> decide
    omega

private theorem unpack {x : Tape} {i j w : Nat} (e : pack x i w=pack x j w) :
    ∀ k<w,x (i+k)=x (j+k) := by
  induction w with
  | zero => intro _ h;omega
  | succ w ih =>
    rw [pack,pack] at e
    have a : pack x i w=pack x j w ∧ x (i+w)=x (j+w) := by
      cases u : x (i+w) <;> cases v : x (j+w) <;> rw [u,v] at e <;>
        simp [Bool.toNat] at e <;> first | omega | exact ⟨by omega,rfl⟩
    intro k l
    by_cases m : k=w
    · subst k;exact a.2
    exact ih a.1 _ (by omega)

theorem periodic (p : Program) (d : Nat) (h : 0<d) (a : shift p d=p) :
    ∃ b r,0<r ∧ b+r≤2^(82*d) ∧ Repeats (stream p) b r := by
  obtain ⟨b,t,l,u,e⟩ := Cascade.duplicate (2^(82*d))
    (fun j => pack (stream p) j (82*d)) (fun _ => bounded _ _ _)
  refine ⟨b,t-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro ge
    by_cases f : i<b+82*d
    · have v := unpack e (i-b) (by omega)
      rw [show b+(i-b)=i by omega,show t+(i-b)=i+(t-b) by omega] at v
      exact v.symm
    apply recur p d i _ (by omega)
    rw [a]
    exact fun j _ _ => ih j (by omega) (by omega)

end Rule30.Twin.Dual
