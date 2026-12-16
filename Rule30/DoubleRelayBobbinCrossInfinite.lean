import Rule30.DoubleRelayBobbinCrossChoice

/-! Every positive pair has non-eventually-periodic control. The
proof separates two tails by the first dyadic place at which their
register counts disagree. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

private theorem factor (x y : Nat) (h : 0<x ∨ 0<y) :
    ∃k a b,x=2^k*a ∧ y=2^k*b ∧ (odd a=true ∨ odd b=true) := by
  generalize u : x+y=m
  induction m using Nat.strongRecOn generalizing x y with
  | ind m ih =>
    by_cases o : odd x=true ∨ odd y=true
    · exact ⟨0,x,y,by simp,by simp,o⟩
    simp [odd] at o
    obtain ⟨k,a,b,p,q,r⟩ := ih (x/2+y/2) (by omega) (x/2) (y/2) (by omega) rfl
    rw [show x=2*(x/2) by omega,show y=2*(y/2) by omega,p,q]
    exact ⟨k+1,a,b,by rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc],
      by rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc],r⟩

private theorem different (q : Choice) (a b : Bool) (h : a=true ∨ b=true) :
    translated q a b≠q := by
  rcases q with ⟨x,y⟩
  decide +revert

theorem separate (s t : State) (p : t.p=s.p) (x : s.x≤t.x) (y : s.y≤t.y)
    (h : s.x<t.x ∨ s.y<t.y) : ∃k,trace t k≠trace s k := by
  obtain ⟨k,a,b,u,v,o⟩ := factor (t.x-s.x) (t.y-s.y) (by omega)
  have eq : t=boost s k a b := by
    rcases t with ⟨i,z,w⟩
    dsimp only at p x y u v
    rw [boost,p]
    congr 1 <;> omega
  rw [eq]
  exact ⟨k,by rw [(independent s k a b).2];exact different _ _ _ o⟩

theorem increasingLater (s : State) (i p : Nat) (l : 0<p) :
    2*(state free s i).x≤(state free s (i+p)).x ∧
    2*(state free s i).y≤(state free s (i+p)).y := by
  have h : 2≤2^p := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [advance]
  have e := growth (state free s i) p
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ h) e.1,
    Nat.le_trans (Nat.mul_le_mul_right _ h) e.2⟩

theorem phases (s : State) (k : Nat) : (state free s (k+1)).p=(trace s k).2 := by
  rw [successor];rfl

theorem aperiodic (s : State) (h : 0<s.x ∨ 0<s.y) (u p : Nat) (l : 0<p) :
    ∃j≥u,trace s (j+p)≠trace s j := by
  by_cases e : trace s (u+p)=trace s u
  · have x := increasingLater s (u+1) p l
    have z := growth s (u+1)
    have g : 0<2^(u+1) := Nat.pow_pos (by decide)
    have a : 0<(state free s (u+1)).x ∨ 0<(state free s (u+1)).y := by
      rcases h with h|h
      · have := Nat.mul_pos g h;omega
      have := Nat.mul_pos g h;omega
    have b : (state free s (u+1+p)).p=(state free s (u+1)).p := by
      rw [show u+1+p=u+p+1 by omega,phases,phases,e]
    obtain ⟨k,t⟩ := separate _ _ b (by omega) (by omega) (by omega)
    refine ⟨u+1+k,by omega,?_⟩
    rw [show u+1+k+p=u+1+p+k by omega,trace,trace,advance _ _ (u+1+p) k,
      advance _ _ (u+1) k]
    exact t
  exact ⟨u,Nat.le_refl _,e⟩

end Rule30.DoubleRelay.Bobbin.Cross
