import Rule30.Ruler

/-!
A bit complemented every 2^k steps has 2^(k+1) distinct cyclic
windows. This elementary observation will distinguish controller
instructions by actual cells in the eastern boundary history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {f : Nat → Bool} {a b p k : Nat}

def Anti (f : Nat → Bool) (k : Nat) := ∀i, f (i+2^k)≠f i

theorem Anti.twice (h : Anti f k) (i : Nat) : f (i+2^(k+1))=f i := by
  have x := h i
  have y := h (i+2^k)
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc]
  cases a : f (i+2^k) <;> cases b : f i <;> cases c : f (i+2^k+2^k) <;> simp_all

private theorem copies {u : Nat → Bool} (q : ∀t,u (t+p)=u t) (t m : Nat) :
    u (t+p*m)=u t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,q,ih]

/-- A shorter period would repeatedly halve to an odd period. That
would identify the two different values half a period apart. -/
theorem Anti.minimum (h : Anti f k) (hp : 0<p) (hl : p<2^(k+1))
    (q : ∀t,f (t+p)=f t) : False := by
  induction k generalizing p f with
  | zero => exact h 0 (by rw [show 2^0=p by omega,q])
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one p with e|e
    · have u : Anti (fun t => f (2*t)) k := by
        intro i
        dsimp only
        rw [Nat.mul_add,Nat.mul_comm 2 (2^k),←Nat.pow_succ]
        exact h _
      rw [Nat.pow_succ] at hl
      apply ih u (p:=p/2) (by omega) (by omega)
      intro t
      rw [Nat.mul_add,show 2*(p/2)=p by omega,q]
    · have z := copies q 0 (2^(k+1))
      have a := copies h.twice (2^(k+1)) (p/2)
      have b : p*2^(k+1)=2^(k+1)+2^(k+1+1)*(p/2) := by
        rw [Nat.mul_comm p,Nat.pow_succ 2 (k+1),Nat.mul_assoc]
        have l : 1+2*(p/2)=p := by omega
        calc
          _ = 2^(k+1)*(1+2*(p/2)) := congrArg ((2^(k+1))*·) l.symm
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]
      rw [Nat.zero_add,b,a] at z
      exact h 0 (by simpa only [Nat.zero_add] using z)

private theorem cycleEqual {u v : Nat → Bool}
    (a : ∀t,u (t+p)=u t) (b : ∀t,v (t+p)=v t) (hp : 0<p)
    (e : ∀t<p,u t=v t) (t : Nat) : u t=v t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<p
    · exact e t l
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [Nat.add_comm,a,b,ih s (by omega)]

theorem Anti.separate (h : Anti f k) (ha : a<2^(k+1)) (hb : b<2^(k+1))
    (e : ∀t<2^(k+1), f (a+t)=f (b+t)) : a=b := by
  have all (t : Nat) : f (a+t)=f (b+t) :=
    cycleEqual (u:=fun t => f (a+t)) (v:=fun t => f (b+t))
      (fun _ => by dsimp only;rw [←Nat.add_assoc,h.twice]) (fun _ => by dsimp only;rw [←Nat.add_assoc,h.twice])
      (Nat.pow_pos (by decide)) e t
  have no (i j : Nat) (l : i<j) (v : j<2^(k+1)) (g : ∀t,f (i+t)=f (j+t)) : False := by
    have r : Anti (fun t => f (i+t)) k := by
      intro t
      dsimp only
      rw [←Nat.add_assoc]
      exact h _
    apply r.minimum (p:=j-i) (by omega) (by omega)
    intro t
    rw [show i+(t+(j-i))=j+t by omega,g]
  by_cases t : a=b
  · exact t
  by_cases l : a<b
  · exact False.elim (no a b l hb all)
  exact False.elim (no b a (by omega) ha (fun r => (all r).symm))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
