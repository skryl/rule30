import Rule30.TransitStrideTriple

/-!
A clock attached to the detector may have any fixed positive period m.
Two preparation ages agreeing modulo p·2^m can be aligned at every
period p·2^k without changing the detector's clock reading.
-/
namespace Rule30.Transit.Stride

variable {m p a b c : Nat}

theorem liftPower (pos : 0<m) (k : Nat) :
    ∃ e, m≤e ∧ k≤e ∧ 2^e%m=2^m%m := by
  obtain ⟨i,j,h,u,r⟩ := Cascade.duplicate m (fun n => 2^n%m) (fun _ => Nat.mod_lt _ pos)
  have step (n : Nat) (b : i≤n) : 2^(n+(j-i))%m=2^n%m := by
    rw [show n+(j-i)=n-i+j by omega,Nat.pow_add,Nat.mul_mod,←r,←Nat.mul_mod,
      ←Nat.pow_add,Nat.sub_add_cancel b]
  have iter (n : Nat) : 2^(m+(j-i)*n)%m=2^m%m := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega),ih]
  have z := Nat.le_mul_of_pos_left k (show 0<j-i by omega)
  exact ⟨m+(j-i)*k,by omega,by omega,iter k⟩

def Align (m p a b : Nat) := ∃ v, v%m=0 ∧ (b+v)%p=a%p

namespace Align

theorem symm (h : Align m p a b) (u : 0<p) : Align m p b a := by
  obtain ⟨v,r,e⟩ := h
  refine ⟨v*(p-1),by rw [Nat.mul_mod,r,Nat.zero_mul,Nat.zero_mod],?_⟩
  rw [←Nat.mod_add_mod a p,←e,Nat.mod_add_mod,Nat.add_assoc,
    show v+v*(p-1)=v*p by rw [Nat.add_comm,←Nat.mul_succ,show (p-1).succ=p by omega],
    Nat.add_mul_mod_self_right]

theorem trans (h : Align m p a b) (g : Align m p b c) : Align m p a c := by
  obtain ⟨v,r,e⟩ := h
  obtain ⟨w,s,f⟩ := g
  exact ⟨w+v,by rw [Nat.add_mod,r,s];simp,by
    rw [←Nat.add_assoc,←Nat.mod_add_mod (c+w) p,f,Nat.mod_add_mod,e]⟩

theorem extra (pos : 0<m) (p k c d : Nat) : Align m (p*2^k) c (c+p*2^m*d) := by
  obtain ⟨e,b,h,q⟩ := liftPower pos k
  let v := p*2^e*d-p*2^m*d
  have g : p*2^m*d+v=p*2^e*d := Nat.add_sub_cancel' (Nat.mul_le_mul_right d
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) b)))
  have s : (p*2^e*d)%m=(p*2^m*d)%m := by
    rw [Nat.mul_mod (p*2^e),Nat.mul_mod (p*2^m),Nat.mul_mod p (2^e),Nat.mul_mod p (2^m),q]
  have z : v%m=0 := by
    have q₁ := Nat.mod_add_div (p*2^m*d) m
    have q₂ := Nat.mod_add_div (p*2^e*d) m
    rw [s] at q₂
    have r : v=m*((p*2^e*d)/m-(p*2^m*d)/m) := by rw [Nat.mul_sub];omega
    rw [r,Nat.mul_mod_right]
  refine ⟨v,z,?_⟩
  rw [Nat.add_assoc,g,show p*2^e*d=p*2^k*(2^(e-k)*d) by
      rw [←Nat.mul_assoc, Nat.mul_assoc p (2^k),←Nat.pow_add,Nat.add_sub_cancel' h],
    Nat.add_mul_mod_self_left]

theorem copy (h : Align m p a b) (pm : 0<m) (pp : 0<p) (t L : Nat) :
    ∃ u<p*m, (L+u)%m=t%m ∧ (b+(L+u))%p=(a+t)%p := by
  obtain ⟨v,r,e⟩ := h
  let q := p*m
  have pos : 0<q := Nat.mul_pos pp pm
  let u := (t+v+q-L%q)%q
  have f : (L+u)%q=(t+v)%q := by
    have := Nat.mod_lt L pos
    unfold u
    rw [Nat.add_mod_mod,←Nat.mod_add_mod L q,Nat.add_sub_cancel' (by omega),Nat.add_mod_right]
  have part (j : Nat) (d : j ∣ q) : (L+u)%j=(t+v)%j :=
    by rw [←Nat.mod_mod_of_dvd _ d,f,Nat.mod_mod_of_dvd _ d]
  refine ⟨u,Nat.mod_lt _ pos,?_,?_⟩
  · rw [part m (Nat.dvd_mul_left _ _),Nat.add_mod,r,Nat.add_zero,Nat.mod_mod]
  rw [←Nat.add_mod_mod b,part p (Nat.dvd_mul_right _ _),Nat.add_mod_mod,
    Nat.add_comm t v,←Nat.add_assoc,←Nat.mod_add_mod (b+v) p,e,Nat.mod_add_mod]

end Align
end Rule30.Transit.Stride
