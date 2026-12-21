import Rule30.BobbinLogicTailPrimeEpochCycleBits

/-!
Sampling a dyadic digit at odd intervals keeps its antiperiod. Its
hold or flip sequence has exactly half its period. In particular the
two opposite phases must make different requests somewhere.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {f : Nat → Bool} {a b p k : Nat}

theorem Anti.skip (h : Anti f k) (i m : Nat) : f (i+2^(k+1)*m)=f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h.twice,ih]

theorem Anti.reduce (h : Anti f k) (i : Nat) : f (i%2^(k+1))=f i := by
  have b := h.skip (i%2^(k+1)) (i/2^(k+1))
  rwa [Nat.mod_add_div,eq_comm] at b

theorem Anti.odd (h : Anti f k) (e : p%2=1) : Anti (fun i => f (p*i)) k := by
  intro t
  dsimp only
  have u : p*2^k=2^k+2^(k+1)*(p/2) := by
    rw [Nat.mul_comm p,Nat.pow_succ,Nat.mul_assoc]
    calc
      _ = 2^k*(1+2*(p/2)) := congrArg ((2^k)*·) (by omega)
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_add,u,←Nat.add_assoc,h.skip]
  exact h _

private theorem complement {a b c d : Bool} (h : a≠b) (g : c≠d) (e : b=d) :
    a=c := (show ∀a b c d : Bool, a≠b → c≠d → b=d → a=c by decide) _ _ _ _ h g e

theorem Anti.halfWindow (h : Anti f k) (ha : a<2^(k+1)) (hb : b<2^(k+1))
    (e : ∀i<2^k,f (a+i)=f (b+i)) : a=b := by
  apply h.separate ha hb
  intro t l
  by_cases q : t<2^k
  · exact e t q
  rw [Nat.pow_succ] at l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [Nat.add_comm (2^k),←Nat.add_assoc,←Nat.add_assoc]
  exact complement (h _) (h _) (e i (by omega))

def request (f : Nat → Bool) (i : Nat) := f i ^^ f (i+1)

theorem Anti.repeats (h : Anti f k) (i : Nat) :
    request f (i+2^k)=request f i := by
  rw [request,request,show i+2^k+1=i+1+2^k by omega]
  exact (show ∀a b c d : Bool, a≠b → c≠d → (a ^^ c)=(b ^^ d) by decide) _ _ _ _ (h _) (h _)

theorem Anti.requests (h : Anti f k) (ha : a<2^k) (hb : b<2^k)
    (e : ∀i<2^k, request f (a+i)=request f (b+i)) : a=b := by
  have g (t : Nat) (l : t<2^k) :
      (f (a+t)=f (b+t) ↔ f a=f b) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have q := e t (by omega)
      rw [request,request] at q
      rw [←Nat.add_assoc,←Nat.add_assoc,←ih (by omega)]
      exact (show ∀a b c d : Bool, (a ^^ b)=(c ^^ d) → (b=d ↔ a=c) by decide) _ _ _ _ q
  by_cases l : f a=f b
  · exact h.halfWindow (by rw [Nat.pow_succ];omega) (by rw [Nat.pow_succ];omega)
      (fun t u => (g t u).mpr l)
  have q : a+2^k=b := by
    apply h.halfWindow <;> try (rw [Nat.pow_succ];omega)
    intro t u
    rw [show a+2^k+t=a+t+2^k by omega]
    exact (show ∀a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (h _)
      (fun v => l ((g t u).mp v))
  omega

theorem Anti.switch (h : Anti f (k+1)) :
    ∃i<2^k,request f i≠request f (i+2^k) := by
  apply Classical.byContradiction
  intro z
  have u (i : Nat) (l : i<2^k) : request f i=request f (i+2^k) :=
    Classical.byContradiction fun q => z ⟨i,l,q⟩
  have a : 0<2^k := Nat.pow_pos (by decide)
  have b : 0=2^k := by
    apply h.requests <;> try (rw [Nat.pow_succ];omega)
    intro t l
    rw [Nat.zero_add,Nat.add_comm (2^k)]
    by_cases e : t<2^k
    · exact u t e
    rw [Nat.pow_succ] at l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [Nat.add_comm (2^k),show i+2^k+2^k=i+2^(k+1) by rw [Nat.pow_succ];omega,
      h.repeats,←u i (by omega)]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
