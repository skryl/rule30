import Rule30.TrackBeaconRadix

/-! Two banks of equal-width records. Swapping their token counts
preserves the length. Their numerical order depends only on which
record acts by the larger affine constant. -/
namespace Rule30.TrackBeacon.Residue
set_option Elab.async false

theorem copies.length (u : Word) (n : Nat) : (copies u n).length=n*u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies.succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies.add (u : Word) (a b : Nat) :
    copies u (a+b)=copies u a++copies u b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add,copies.succ,copies.succ,ih,List.append_assoc]

def blocks (X Y : Word) (x y : Nat) := copies X (2^x-1)++copies Y (2^y-1)

def banks (X Y A B C : Word) (x y : Nat) :=
  A++blocks X Y x y++B++blocks X Y x y++C

theorem common {X : Word} (Y A B C : Word) (l : 0<X.length) {x y k : Nat}
    (g : k≤x) (f : x≤y) :
    k≤(banks X Y A B C x y).length ∧
    (banks X Y A B C x y).take k=(banks X Y A B C y x).take k := by
  have step (a b : Nat) (h : x≤a) :
      ∃v,banks X Y A B C a b=(A++copies X (2^x-1))++v := by
    have p : 2^x-1≤2^a-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le p
    simp only [banks,blocks,e,copies.add,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨u,e⟩ := step x y (Nat.le_refl _)
  obtain ⟨v,d⟩ := step y x f
  have t : k≤(A++copies X (2^x-1)).length := by
    rw [List.length_append,copies.length]
    have := Nat.lt_two_pow_self (n:=x)
    have w := Nat.le_mul_of_pos_right (2^x-1) l
    omega
  rw [e,d,List.take_append_of_le_length t,List.take_append_of_le_length t,List.length_append]
  exact ⟨by omega,rfl⟩

namespace Radix
variable {r : Radix} {u v s t : Word} {x y : Nat}

structure Below (r : Radix) (u v : Word) : Prop where
  size : u.length=v.length
  ord : r.apply u 0≤r.apply v 0

theorem Below.id (r : Radix) (u : Word) : r.Below u u :=
  ⟨rfl,Nat.le_refl _⟩

theorem Below.monotone (h : r.Below u v) (a : x≤y) : r.apply u x≤r.apply v y := by
  rw [affine,affine r v y,slope,slope,h.size]
  exact Nat.add_le_add h.ord (Nat.mul_le_mul_left _ a)

theorem Below.join (a : r.Below u v) (b : r.Below s t) : r.Below (u++s) (v++t) := by
  constructor
  · rw [List.length_append,List.length_append,a.size,b.size]
  rw [Radix.join,Radix.join]
  exact a.monotone b.ord

theorem Below.repeat (a : r.Below u v) (n : Nat) : r.Below (copies u n) (copies v n) := by
  induction n with
  | zero => exact Below.id r []
  | succ n ih => rw [copies.succ,copies.succ];exact a.join ih

theorem Below.forward (a : r.Below u v) (h : x≤y) :
    r.Below (blocks u v y x) (blocks u v x y) := by
  have b : 2^x-1≤2^y-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le b
  rw [Residue.blocks,Residue.blocks,e,copies.add u,Nat.add_comm (2^x-1) k,copies.add v,
    List.append_assoc]
  exact (Below.id r _).join ((a.repeat k).join (Below.id r _))

theorem Below.reverse (a : r.Below v u) (h : x≤y) :
    r.Below (blocks u v x y) (blocks u v y x) := by
  have b : 2^x-1≤2^y-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le b
  rw [Residue.blocks,Residue.blocks,e,copies.add u,Nat.add_comm (2^x-1) k,copies.add v,
    List.append_assoc (copies u _)]
  exact (Below.id r _).join ((a.repeat k).join (Below.id r _))

theorem Below.padded (a : r.Below (blocks u v x y) (blocks u v y x)) (A B C : Word) :
    r.Below (banks u v A B C x y) (banks u v A B C y x) :=
  ((((Below.id r _).join a).join (Below.id r _)).join a).join (Below.id r _)

theorem agree {m : Nat} (h : 0<m)
    (e : r.key m (copies u (2^x-1))=r.key m (copies u (2^y-1)))
    (f : r.key m (copies v (2^x-1))=r.key m (copies v (2^y-1)))
    (A B C : Word) (z : Nat) :
    r.apply (banks u v A B C x y) z%m=r.apply (banks u v A B C y x) z%m := by
  simp only [banks,blocks,join]
  exact congr h rfl (congr h e (congr h f.symm (congr h rfl
    (congr h e (congr h f.symm rfl)))))

theorem together (r : Radix) (u v : Word) {m : Nat} (h : 0<m) (T : Nat) :
    ∃x y,T<x ∧ x<y ∧ ∀A B C z,
      r.apply (banks u v A B C x y) z%m=r.apply (banks u v A B C y x) z%m := by
  obtain ⟨a,p,b,g⟩ := r.cycle u h
  obtain ⟨c,q,d,f⟩ := r.cycle v h
  let x := a+c+T+1
  have pos := Nat.mul_pos b d
  refine ⟨x,x+p*q,by unfold x;omega,by omega,?_⟩
  exact agree h (g _ _ (by unfold x;omega) (by unfold x;omega)
    (Nat.add_mul_mod_self_left _ _ _).symm)
    (f _ _ (by unfold x;omega) (by unfold x;omega) (by rw [Nat.mul_comm p q,Nat.add_mul_mod_self_left]))

end Radix
end Rule30.TrackBeacon.Residue
