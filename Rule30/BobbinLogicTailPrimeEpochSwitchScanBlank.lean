import Rule30.BobbinLogicTailPrimeEpochSwitchScanInstall

/-! On a single-bit seed the initial logical word is completely blank.
It undergoes infinitely many sweeps with a constant inlet. The inverse
map measures how quickly two different dates can first be distinguished. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 5000000

def blank : Word := fun _ => (false,false)
def seed := strip blank 0 (fun _ => false)
def pulses := ordinary seed 0
def history := evolve (inlet true) blank

theorem single (c : Bool) (z : Int) :
    seed c z = if z= -1 then c else false := by
  by_cases h : z= -1
  · subst z
    rfl
  rw [if_neg h]
  by_cases e : 0≤z
  · exact (outside _ _ _ _).1 z e
  exact (outside blank 0 (fun _ => false) c).2 z (by omega)

private theorem vacant (c : Bool) (t : Nat) (z : Int) (l : z+↑t< -1) :
    Rule30.run (seed c) t z=false := by
  induction t generalizing z with
  | zero => rw [run,single,if_neg (by omega)]
  | succ t ih =>
    rw [run,step,localRule,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem empty (c : Bool) : word pulses c 1 0=blank := by
  funext i
  unfold word cell pulses ordinary
  rw [vacant _ _ _ (by omega),vacant _ _ _ (by omega)]
  rfl

theorem actual (t : Nat) :
    word pulses true 1 t = history t ∧ rowWord pulses true 1 t = simultaneous (history t) := by
  have h := whole (follows seed 0) true (by decide : 1≤1) 0 t
  have e : ports pulses true 1 0=inlet true := fixed _ _ _ _
  change word pulses true 1 (0+t) = evolve (ports pulses true 1 0) (word pulses true 1 0) t at h
  rw [Nat.zero_add,e,empty] at h
  refine ⟨h,?_⟩
  rw [←flatten (w:=pulses) (follows _ _),h]
  rfl

/-- A whole infinite blank suffix accepts writes, one per tick along
the diagonal. It is not an instantaneous infinite change on row 1. -/
theorem awakened (i : Nat) : history 1 i=(true,false) := by
  have e (j : Nat) : flow (true,false) blank j=(true,false) ∨
      flow (true,false) blank j=(true,true) := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [flow]
      rcases ih with h|h <;> rw [h] <;> exact Or.inr rfl
  change write (flow (true,false) blank i) (blank i)=(true,false)
  rcases e i with h|h <;> rw [h] <;> rfl

theorem plus (c : Bool) (w : Word) (s t : Nat) :
    evolve (inlet c) w (s+t)=evolve (inlet c) (evolve (inlet c) w s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,evolve,evolve,ih]
    rfl

def rewind : Nat → Word
  | 0 => blank
  | k+1 => undo (true,false) (rewind k)

theorem border (k : Nat) : (∀i, k≤i → rewind k i=blank i) ∧
    rewind (k+1) k=(true,false) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl,rfl⟩
  | succ k ih =>
    have h : ∀i, k+1≤i → rewind (k+1) i=blank i := by
      intro i l
      cases i with
      | zero => omega
      | succ i =>
        rw [rewind,undo,ih.1 _ (by omega),ih.1 _ (by omega)]
        rfl
    refine ⟨h,?_⟩
    rw [rewind,undo,ih.2,h _ (by omega)]
    rfl

theorem reset (k : Nat) : evolve (inlet true) (rewind k) k = blank := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm k 1,plus,Nat.add_comm 1 k]
    have e : evolve (inlet true) (rewind (k+1)) 1 = rewind k := onto _ _
    rw [e,ih]

/-- Every positive distance between sweep dates supplies its own
upper bound on a distinguishing prefix. -/
theorem separate (s k : Nat) : ¬Agree (k+1) (history (s+(k+1))) (history s) := by
  unfold history
  rw [Nat.add_comm s (k+1),plus,no_return]
  intro h
  have a : Agree (k+1) (evolve (inlet true) blank (k+1))
      (evolve (inlet true) (rewind (k+1)) (k+1)) := by rw [reset];exact h
  have q := (no_return _ _).mp a k (by omega)
  rw [(border k).2] at q
  exact Bool.noConfusion (congrArg Prod.fst q)

end Rule30.WriteChain.Scan
