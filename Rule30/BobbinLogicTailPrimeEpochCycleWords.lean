import Rule30.BobbinLogicTailPrimeEpochCycleDigits

/-!
Read arbitrary widths of a family of bits with successive dyadic
antiperiods. Every word occurs once per period. The proof picks the
visit by preserving all already selected lower bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle

set_option Elab.async false
set_option maxHeartbeats 3000000

def Digits (f : Nat → Nat → Bool) := ∀i,Anti (f i) i
def read (f : Nat → Nat → Bool) (m t : Nat) : Fin m → Bool := fun i => f i.val t

variable {f g : Nat → Nat → Bool} {m i : Nat}

theorem Digits.fixed (h : Digits f) (l : i<m) (t k : Nat) :
    f i (t+2^m*k)=f i t := by
  have e : 2^m=2^(i+1)*2^(m-(i+1)) := by rw [←Nat.pow_add,Nat.add_sub_of_le l]
  rw [e,Nat.mul_assoc,(h i).skip]

theorem Digits.cycle (h : Digits f) (l : i<m) (t : Nat) :
    f i (t+2^m)=f i t := by simpa only [Nat.mul_one] using h.fixed l t 1

theorem Digits.reduce (h : Digits f) (m t : Nat) :
    read f m (t%2^m)=read f m t := by
  funext i
  have a := h.fixed i.isLt (t%2^m) (t/2^m)
  rw [Nat.mod_add_div] at a
  exact a.symm

theorem Digits.find (h : Digits f) (m : Nat) (w : Fin m → Bool) :
    ∃t<2^m,read f m t=w := by
  induction m with
  | zero => exact ⟨0,by decide,by funext i;exact Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨t,l,e⟩ := ih (fun i => w i.castSucc)
    have a (b : Nat) (q : ∀i<m, f i b=f i t) (z : f m b=w (Fin.last m)) :
        read f (m+1) b=w := by
      funext i
      by_cases g : i.val<m
      · exact (q _ g).trans (congrFun e ⟨i,g⟩)
      have v : i=Fin.last m := Fin.ext (by simp;omega)
      rw [v]
      exact z
    rw [Nat.pow_succ]
    by_cases g : f m t=w (Fin.last m)
    · exact ⟨t,by omega,a t (fun _ _ => rfl) g⟩
    have z : f m (t+2^m)=w (Fin.last m) :=
      (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ (h m t) g
    exact ⟨t+2^m,by omega,a _ (fun _ v => h.cycle v t) z⟩

private theorem highBit {a b p : Nat} (ha : a<2*p) (hb : b<2*p) (g : a%p=b%p) :
    a=b ∨ a=b+p ∨ b=a+p := by
  have parts (u : Nat) (l : u<2*p) : u=u%p ∨ u=u%p+p := by
    by_cases q : u<p
    · exact Or.inl (Nat.mod_eq_of_lt q).symm
    right
    rw [Nat.mod_eq_sub_mod (by omega : u≥p),Nat.mod_eq_of_lt (by omega : u-p<p)]
    omega
  have := parts a ha
  have := parts b hb
  omega

theorem Digits.unique (h : Digits f) (m a b : Nat) (u : a<2^m) (v : b<2^m)
    (e : read f m a=read f m b) : a=b := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    have t : read f m a=read f m b := by
      funext j
      exact congrFun e j.castSucc
    have z := ih (a%2^m) (b%2^m) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by rw [h.reduce,h.reduce,t])
    have q : f m a=f m b := congrFun e (Fin.last m)
    rw [Nat.pow_succ,Nat.mul_comm (2^m)] at u v
    rcases highBit u v z with l|l|l
    · exact l
    · rw [l] at q
      exact False.elim (h m b q)
    rw [l] at q
    exact False.elim (h m a q.symm)

theorem Digits.exact (h : Digits f) (m a b : Nat) :
    read f m a=read f m b ↔ a%2^m=b%2^m := by
  rw [←h.reduce m a,←h.reduce m b]
  exact ⟨h.unique m _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.mod_lt _ (Nat.pow_pos (by decide))),congrArg (read f m)⟩

/-- The two readings give a permutation on all words, even if
the higher cells at different visits are unrelated. -/
theorem Digits.transfer (h : Digits f) (a : Digits g) (m : Nat) (w : Fin m → Bool) :
    ∃v : Fin m → Bool,(∃t<2^m, read f m t=w ∧ read g m t=v) ∧
       ∀j,read f m j=w ↔ read g m j=v := by
  obtain ⟨t,l,e⟩ := h.find m w
  exact ⟨read g m t,⟨t,l,e,rfl⟩,fun j => by rw [←e,h.exact,a.exact]⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
