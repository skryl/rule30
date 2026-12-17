import Rule30.BobbinLogicBranchRelay

/-! Sharp phase exponent. The earlier cancellation bound is attained
by a single orbit at each positive depth. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act rep)
set_option Elab.async false

def rank (n : Nat) := n-n/3

theorem witness (n : Nat) (p : 0<n) :
    ∃w s : Tape,Match w base ∧ s.length=n ∧ act (rep w (5^(rank n-1))) s≠s := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤3
    · have e : n=1 ∨ n=2 ∨ n=3 := by omega
      rcases e with rfl|rfl|rfl
      · exact ⟨base,[0],(matchValid 0).refl _,rfl,by decide +kernel⟩
      · exact ⟨base,[0,0],(matchValid 0).refl _,rfl,by decide +kernel⟩
      · exact ⟨base,port,(matchValid 0).refl _,rfl,visit ⟨4,by decide⟩⟩
    obtain ⟨v,s,g,l,a⟩ := ih (n-3) (by omega) (by omega)
    obtain ⟨w,f,d⟩ := relay (n-3) v g
    refine ⟨w,port++s,f,by rw [List.length_append,l,show port.length=3 by rfl];omega,?_⟩
    rw [show rank n-1=2+(rank (n-3)-1) by unfold rank;omega,Nat.pow_add]
    change act (rep w (25*_)) _≠_
    rw [d.repeat _ s l]
    exact fun e => a (List.append_cancel_left e)

theorem cancel (w s : Tape) : act (rep w (5^rank s.length)) s=s :=
  Affine.hidden w s _ (by unfold rank;omega)

theorem powerReturn {w s : Tape} {k : Nat} (h : act (rep w k) s=s) (j : Nat) :
    act (rep w (k*j)) s=s := by
  induction j with
  | zero => rw [Nat.mul_zero,rep,Action.none]
  | succ j ih => rw [Nat.mul_succ,Action.rep.add,Action.append,ih,h]

private theorem firstFactor {w s : Tape} (e k : Nat) (a : act (rep w (5^(e+1))) s=s)
    (b : act (rep w (5^e)) s≠s) (p : act (rep w k) s=s) : 5 ∣ k := by
  apply Classical.byContradiction
  intro h
  have q : k%5≠0 := fun f => h (Nat.dvd_of_mod_eq_zero f)
  have d (x : Digit) : x.val≠0 → (x.val*x.val^3)%5=1 := by decide +revert
  let y := (phase k).val^3
  have t : (k*y)%5=1 := by rw [←Nat.mod_mul_mod]; exact d (phase k) q
  have v := powerReturn p (y*5^e)
  have g := Nat.mod_add_div (k*y) 5
  rw [t,Nat.add_comm] at g
  rw [←Nat.mul_assoc,←g,Nat.add_mul,Nat.one_mul,
    show 5*(k*y/5)*5^e=5^(e+1)*(k*y/5) by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_comm (k*y/5),Nat.mul_assoc],
    Action.rep.add,Action.append,powerReturn a] at v
  exact b v

theorem divisible {w s : Tape} (e k : Nat) (a : act (rep w (5^(e+1))) s=s)
    (b : act (rep w (5^e)) s≠s) (p : act (rep w k) s=s) : 5^(e+1) ∣ k := by
  induction e generalizing w k with
  | zero => exact firstFactor 0 k a b p
  | succ e ih =>
    obtain ⟨t,rfl⟩ := firstFactor _ _ a b p
    rw [Nat.pow_succ',Action.rep.mul] at a
    rw [Nat.pow_succ',Action.rep.mul] at b
    rw [Action.rep.mul] at p
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih t a b p)

theorem exactPeriod (n : Nat) (p : 0<n) :
    ∃w s : Tape,s.length=n ∧ ∀k,act (rep w k) s=s ↔ 5^rank n ∣ k := by
  obtain ⟨w,s,_,l,b⟩ := witness n p
  have h := cancel w s
  rw [l] at h
  refine ⟨w,s,l,?_⟩
  intro k
  constructor
  · have e : rank n-1+1=rank n := by unfold rank;omega
    have a : act (rep w (5^(rank n-1+1))) s=s := by rw [e,h]
    intro j
    simpa only [e] using divisible _ k a b j
  · rintro ⟨m,rfl⟩
    exact powerReturn h _

theorem sharp (n k : Nat) :
    (∀w s : Tape,s.length=n → act (rep w k) s=s) ↔ 5^rank n ∣ k := by
  constructor
  · intro h
    cases n with
    | zero => exact Nat.one_dvd k
    | succ n =>
      obtain ⟨w,s,l,e⟩ := exactPeriod (n+1) (Nat.succ_pos _)
      exact (e k).mp (h _ _ l)
  rintro ⟨m,rfl⟩ w s rfl
  exact powerReturn (cancel w s) _

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
