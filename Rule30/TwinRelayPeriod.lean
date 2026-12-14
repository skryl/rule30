import Rule30.TwinRelayStream

/-!
Cyclic code gives an ultimately periodic physical stock. A period d
of the script induces a recurrence with memory 77d, so one repeated
window suffices. The stock need not be enumerated by the encoder.
-/
namespace Rule30.Twin.Loop
open RingScan

variable {x : Tape} {r i : Nat} {p : Script}

theorem back_shift (a : Carry) (h : 2≤i) (e : ∀ j,j≤i → i≤j+2 → x (j+r)=x j) :
    back a x (i+r)=back a x i := by
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le h
  rw [show i=k+2 by omega,show k+2+r=k+r+2 by omega,back,back,
    show k+r+2=k+2+r by omega,show k+r+1=k+1+r by omega,
    e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem prep_shift (h : 6≤i) (e : ∀ j,j≤i → i≤j+6 → x (j+r)=x j) :
    prepare x (i+r)=prepare x i := by
  apply back_shift _ (by omega)
  intro l _ _
  apply back_shift _ (by omega)
  intro m _ _
  apply back_shift _ (by omega)
  exact fun _ _ _ => e _ (by omega) (by omega)

theorem recur (p : Script) (d i r : Nat) (h : 77*d≤i)
    (e : ∀ j,j+71*d≤i → i≤j+77*d →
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
    rw [show i+r=i-71+r+71 by omega,rest,show i=i-71+71 by omega,rest]
    rw [show i-71+71-71=i-71 by omega]
    apply prep_shift (by omega)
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

theorem periodic (p : Script) (d : Nat) (h : 0<d) (a : shift p d=p) :
    ∃ b r,0<r ∧ b+r≤2^(77*d) ∧ Repeats (stream p) b r := by
  obtain ⟨b,t,l,u,e⟩ := Cascade.duplicate (2^(77*d))
    (fun j => pack (stream p) j (77*d)) (fun _ => bounded _ _ _)
  refine ⟨b,t-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro ge
    by_cases f : i<b+77*d
    · have v := unpack e (i-b) (by omega)
      rw [show b+(i-b)=i by omega,show t+(i-b)=i+(t-b) by omega] at v
      exact v.symm
    apply recur p d i _ (by omega)
    rw [a]
    exact fun j _ _ => ih j (by omega) (by omega)

end Rule30.Twin.Loop
