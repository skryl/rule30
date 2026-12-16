import Rule30.CopperGuardCarrierWest

/-!
Any tick on the westbound ray is decisive. The replacement
trajectory is diagnostic only. Ordinary reception has no changes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier

theorem receives (d : Nat) (l : 2≤d) (y : Row) :
    (∃ t, listen (arm d y) t=true) ↔ y d=true := by
  obtain ⟨h,e⟩ := armed d y
  constructor
  · rintro ⟨t,k⟩
    exact e.symm.trans ((answer h t).mp k).2
  intro g
  exact ⟨d-2,(answer h _).mpr ⟨by omega,e.trans g⟩⟩

theorem armedLater (z : Nat → Bool) (T : Nat) (x : Row) (d : Nat)
    (p : ∀ i<T, z i=false) (a : ∀ i, z (T+i)=run x i 0) (h : Gap x d) (t : Nat) :
    report (fun i => z (t+i))=true ↔ t+2=T+d ∧ x d=true := by
  have b (i : Nat) (g : i<T+d) : z i=false := by
    by_cases v : i<T
    · exact p _ v
    have e := a (i-T)
    rw [Nat.add_sub_of_le (by omega)] at e
    rw [e]
    exact (approach h _ (by omega)).1.2.2.2 _ (by omega) (by omega)
  obtain ⟨o,r⟩ := approach h d (Nat.le_refl d)
  rw [Nat.sub_self] at o
  have f := initial o
  have e : (z (T+d) && z (T+d+1) && z (T+d+2))=x d := by
    rw [a,Nat.add_assoc,Nat.add_assoc,a,a,run_add x d 1,run_add x d 2,f.1]
    simpa using r
  by_cases v : t+2=T+d
  · simp only [report,Nat.add_zero,b t (by omega),b (t+1) (by omega),
      Bool.not_false,Bool.true_and,v,show t+3=T+d+1 by omega,show t+4=T+d+2 by omega,e]
    simp
  by_cases u : T≤t
  · have q : (fun i => z (t+i))=(fun i => run x (t-T+i) 0) := by
      funext i;rw [←a,show T+(t-T+i)=t+i by omega]
    rw [q]
    exact (answer h _).trans (by simp [v,show t-T+2≠d by omega])
  simp only [report,Nat.add_zero,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨_,u1⟩,u2⟩,u3⟩,_⟩
    by_cases w : t+2<T+d
    · rw [b _ w] at u2;contradiction
    have : d=0 := by omega
    subst d
    rw [show t+1=T+0 by omega,a,run] at u1
    rw [show t+2=T+1 by omega,a] at u2
    rw [show t+3=T+2 by omega,a] at u3
    rw [(initial h).2 u1 u2] at u3;contradiction
  exact fun r => False.elim (v r.1)

def divert (x : Row) (d T : Nat) (a : Bool) : Row :=
  fun i => if i=↑(d-T) then a else run x T i

def changed (x : Row) (d T : Nat) (a : Bool) (t : Nat) : Bool :=
  if t<T then run x t 0 else run (divert x d T a) (t-T) 0

theorem selected {x : Row} {d : Nat} (h : Gap x d) (T : Nat) (u : T≤d)
    (a : Bool) (t : Nat) :
    report (fun i => changed x d T a (t+i))=true ↔ t+2=d ∧ a=true := by
  obtain ⟨p,q,b,e⟩ := (approach h T u).1
  have k : Gap (divert x d T a) (d-T) := by
    unfold Gap divert
    refine ⟨?_,?_,?_,?_⟩
    · intro i l;rw [if_neg (by omega),p _ l]
    · rw [if_neg (by omega),q]
    · rw [if_neg (by omega),b]
    intro i l r;rw [if_neg (by omega),e _ l r]
  have g (i : Nat) (l : i<T) : changed x d T a i=false := by
    rw [changed,if_pos l]
    exact (approach h i (by omega)).1.2.2.2 _ (by omega) (by omega)
  have w (i : Nat) : changed x d T a (T+i)=run (divert x d T a) i 0 := by
    rw [changed,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [armedLater _ _ _ _ g w k,Nat.add_sub_of_le u,divert,if_pos rfl]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
