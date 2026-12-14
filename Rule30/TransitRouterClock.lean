import Rule30.TransitRouterPair

/-!
At any tick the finite upper suffix through the program cell
determines both the program bit and the exact phase of that gate.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open Junction (odd)

private theorem factor {k m : Nat} (h : ¬2*2^k ∣ m) :
    ∃ n b, m*n=2^k*(2*b+1) := by
  have pos : 0<m := by
    by_cases z : m=0
    · exact False.elim (h (by rw [z];exact Nat.dvd_zero _))
    omega
  obtain ⟨l,b,u⟩ := decompose m pos
  have le : l≤k := by
    by_cases low : l≤k
    · exact low
    apply False.elim
    apply h
    rw [Nat.mul_comm,← Nat.pow_succ,u]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : k+1≤l)) (Nat.dvd_mul_right _ _)
  exact ⟨2^(k-l),b,by rw [u,Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le le]⟩

private theorem cancel {a b c p : Nat} (pos : 0<p) (h : (a+b)%p=(a+c)%p) : b%p=c%p := by
  have v : (a+(p-a%p))%p=0 := by
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ pos)),Nat.mod_self]
  have q (x : Nat) : (a+x+(p-a%p))%p=x%p := by
    rw [show a+x+(p-a%p)=x+(a+(p-a%p)) by omega,← Nat.add_mod_mod,v,Nat.add_zero]
  rw [← q b,← q c,← Nat.mod_add_mod,h,Nat.mod_add_mod]

variable (s : Base)

private theorem least {t u : Nat}
    (h : Matches (frame s.e.seed (t+u)) (frame s.e.seed t) s.q) : 2*s.p ∣ u := by
  apply Classical.byContradiction
  intro no
  rw [s.power] at no
  obtain ⟨n,b,v⟩ := factor no
  rw [← s.power] at v
  rw [add] at h
  have z := h.times n s.j (by unfold q;omega)
  have a (k : Nat) : s.d (t+s.p*k)=(s.d t ^^ odd k) := by
    induction k with
    | zero => simp [odd]
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,s.d_flip,ih,Junction.next]
      exact (show ∀ a b : Bool, (!(a ^^ b))=(a ^^ !b) by decide) _ _
  rw [← add,v] at z
  change s.d (t+s.p*(2*b+1))=s.d t at z
  rw [a,odd,decide_eq_true (show (2*b+1)%2=1 by omega),Bool.xor_true] at z
  exact (show ∀ a : Bool, (!a)≠a by decide) _ z

theorem phase {t u : Nat} (h : Matches (frame s.e.seed t) (frame s.e.seed u) s.q) :
    t%(2*s.p)=u%(2*s.p) := by
  have go (a b : Nat) (l : a≤b) (m : Matches (frame s.e.seed b) (frame s.e.seed a) s.q) :
      a%(2*s.p)=b%(2*s.p) := by
    have c := s.least (u:=b-a) (t:=a) (by rw [Nat.add_sub_of_le l];exact m)
    obtain ⟨k,z⟩ := c
    have eq : b=a+2*s.p*k := by omega
    rw [eq,Nat.add_mul_mod_self_left]
  rcases Nat.le_total t u with a|a
  · exact go _ _ a h.swap
  exact (go _ _ a h).symm

namespace Live
variable {s} {b c : Bool} {u t : Nat} {x : Row}

theorem same (a : s.Live b x t) (z : s.Live c x u) : b=c ∧ t%(2*s.p)=u%(2*s.p) := by
  have e := s.phase (a.parent.swap.join z.parent)
  have r : (t+1)%s.p=(u+1)%s.p := by
    have h := congrArg (fun k => k%s.p) e
    have d : s.p ∣ 2*s.p := Nat.dvd_mul_left _ _
    dsimp only at h
    rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,Nat.add_assoc,Nat.add_assoc,
      ← Nat.mod_add_mod,← s.residue, Nat.add_comm 1,← Nat.mod_add_mod (s.stage c),
      ← s.residue,Nat.add_comm 1 u] at h
    exact cancel s.positive h
  let k := s.p-(t+1)%s.p
  have m : s.p ∣ t+k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show t+k+1=t+1+k by omega,← Nat.mod_add_mod]
    unfold k
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ s.positive)),Nat.mod_self]
  have n : s.p ∣ u+k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show u+k+1=u+1+k by omega,← Nat.mod_add_mod,← r,
      Nat.mod_add_mod,show t+1+k=t+k+1 by omega]
    exact Nat.mod_eq_zero_of_dvd m
  have eq : b=c := ((a.time k).cell m).2.1.symm.trans ((z.time k).cell n).2.1
  rw [eq] at e
  exact ⟨eq,cancel (Nat.mul_pos (by decide) s.positive) e⟩

end Live
end Rule30.Transit.Router.Base
