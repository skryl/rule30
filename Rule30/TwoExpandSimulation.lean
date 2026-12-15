import Rule30.TwoExpandStep

/-! Halting and the stationary detector contract transfer back
through variable-length blocks. -/
namespace Rule30.Two.Expand
variable {Q : Type} {p : Q → Instr Q} {c : Config Q} {d : Detector}

theorem add {α : Type} (f : α → α) (s : α) (a b : Nat) :
    iterateSource f s (a+b)=iterateSource f (iterateSource f s a) b := by
  induction a generalizing s with
  | zero => simp [iterateSource]
  | succ a ih => rw [Nat.succ_add,iterateSource,ih];rfl

def elapsed (p : Q → Instr Q) (c : Config Q) : Nat → Nat
  | 0 => 0
  | n+1 => cost p c + elapsed p (step p c) n

def waste (p : Q → Instr Q) (c : Config Q) : Nat → Nat
  | 0 => 0
  | n+1 => spent p c + waste p (step p c) n

theorem trajectory (p : Q → Instr Q) (c : Config Q) (k n : Nat) :
    iterateSource (tick (table p)) (encode c k) (elapsed p c n)=
      encode (iterateSource (step p) c n) (k+waste p c n) := by
  induction n generalizing c k with
  | zero => rfl
  | succ n ih => rw [elapsed,add,action,ih,iterateSource,waste,Nat.add_assoc]

theorem costs (p : Q → Instr Q) (c : Config Q) (n : Nat) :
    waste p c n≤n ∧ elapsed p c n≤3*n := by
  induction n generalizing c with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [waste,elapsed]
    have := charges p c
    specialize ih (step p c)
    omega

theorem equivalent (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    Halts (step p) (stopped p) c ↔
      Halts (tick (table p)) (done (table p)) (encode c k) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨elapsed p c n,by rw [trajectory,legal];exact h⟩
  rintro ⟨n,a⟩
  induction n using Nat.strongRecOn generalizing c k with
  | ind n ih =>
    by_cases h : stopped p c
    · exact ⟨0,h⟩
    have u := (charges p c).2.1.mpr h
    have l := Nat.le_of_not_gt (fun g => inside p c k n g a)
    rw [←Nat.add_sub_of_le l,add,action] at a
    obtain ⟨i,f⟩ := ih _ (show n-cost p c<n by omega) _ _ a
    exact ⟨i+1,f⟩

theorem block {a : Q → Order Q} (h : Simulation (tick a) (done a) d)
    {z : Row} {s : State Q} (r : h.Rel s z) (n : Nat)
    (v : ∀ i, i<n → ¬done a (iterateSource (tick a) s i)) :
    ∃ t, (0<n → 0<t) ∧ h.Rel (iterateSource (tick a) s n) (run z t) ∧
      ∀ j, j<t → ¬d.fires (run z j) := by
  induction n generalizing s z with
  | zero => exact ⟨0,fun g => g,r,fun j l => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨t,l,u,g⟩ := h.advance r (v 0 (by omega))
    obtain ⟨b,_,f,e⟩ := ih u (fun i d => v (i+1) (by omega))
    refine ⟨t+b,fun _ => by omega,by rw [run_add];exact f,?_⟩
    intro j k
    by_cases y : j<t
    · exact g j y
    have w := e (j-t) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : t≤j)] at w

def lift (h : Simulation (tick (table p)) (done (table p)) d) : Realizes p d where
  Rel c z := ∃ k, h.Rel (encode c k) z
  finish := by
    rintro c z ⟨k,r⟩ a
    exact h.finish r ((legal p c k).mpr a)
  advance := by
    rintro c z ⟨k,r⟩ a
    obtain ⟨t,l,u,g⟩ := block h r _ (inside p c k)
    rw [action] at u
    exact ⟨t,l ((charges p c).2.1.mpr a),⟨_,u⟩,g⟩

end Rule30.Two.Expand
