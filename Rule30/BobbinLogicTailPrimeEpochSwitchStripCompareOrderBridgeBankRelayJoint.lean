import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayTurn

/-! A physical decision with two essential operands. In each of
the two directions, some fixed value of the other operand reveals
a change. A phase which sees only the upper operand becomes joint
one quarter turn later. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay

def joint (f : Bool → Bool → Bool) :=
  (∃b : Bool,f false b≠f true b) ∧ (∃a : Bool,f a false≠f a true)

def table (t n : Nat) (w : Nat → Bool) (i : Nat) (q r : Bool) :=
  Shield.signal t (n+1) (slot w n q) r i

def flat (f : Bool → Bool → Bool) :=
  f false false=f true false ∧ f false true=f true true

instance (f : Bool → Bool → Bool) : Decidable (flat f) := by unfold flat;infer_instance

def offset (t n : Nat) (w : Nat → Bool) :=
  let i := Shield.choose t (n+1) (slot w n false)
  if flat (table t n w i) then i+span n else i

def combine (t n : Nat) (w : Nat → Bool) := table t n w (offset t n w)

variable (t n : Nat) (w : Nat → Bool)

theorem rotate (i : Nat) (q r : Bool) :
    table t n w (i+span n) q r=table t n w i (!q) (advance t n w q r) := by
  have a : Shield.matchesAt seed (position t n w q r+span n)
      (position t n w (!q) (advance t n w q r)) 0 (tap (n+1)) := next _ _ _ _ _
  have g := Shield.reached a (u:=Shield.delay (n+1)+i) (Nat.le_add_right _ _)
    (↑(Shield.gate (n+1))-2) (by unfold Shield.gate;omega)
  rw [show position t n w q r+span n+(Shield.delay (n+1)+i)=
    position t n w q r+(Shield.delay (n+1)+(i+span n)) by omega] at g
  rw [table,table,Shield.signal,Shield.signal,Carrier.sample_eq,Carrier.sample_eq]
  exact g

private theorem changed (a : Bool → Bool → Bool)
    (p : ∀u v : Bool,a (!u) (a u v)=(!v)) : joint a := by
  have f (u : Bool) : a u false≠a u true := by
    intro e
    have z := p u false
    rw [e,p] at z
    contradiction
  refine ⟨⟨false,?_⟩,⟨false,f false⟩⟩
  have z : a true (a false false)=true := p false false
  cases e : a false false with
  | false => rw [e] at z;rw [z];decide
  | true =>
    rw [e] at z
    exact fun g => f true (g.symm.trans z.symm)

private theorem needed (f : Bool → Bool → Bool)
    (a : f false false≠f false true) (b : ¬flat f) : joint f := by
  refine ⟨?_,⟨false,a⟩⟩
  by_cases c : f false false=f true false
  · exact ⟨true,fun d => b ⟨c,d⟩⟩
  exact ⟨false,c⟩

private theorem converted (f a g : Bool → Bool → Bool) (hr : ∀q r : Bool,g q r=f (!q) (a q r))
    (h : f false false≠f false true) (b : flat f) (j : joint a) : joint g := by
  have d (u v : Bool) : f u v=f false v := by
    cases u
    · rfl
    cases v
    · exact b.1.symm
    exact b.2.symm
  have inj (u v : Bool) (ne : u≠v) : f false u≠f false v := by
    cases u <;> cases v <;> first | contradiction | exact h | exact Ne.symm h
  have e (u v : Bool) : g u v=f false (a u v) := (hr u v).trans (d _ _)
  obtain ⟨⟨v,bv⟩,⟨u,bu⟩⟩ := j
  refine ⟨⟨v,?_⟩,⟨u,?_⟩⟩
  · rw [e,e];exact inj _ _ bv
  rw [e,e];exact inj _ _ bu

theorem usesBoth : joint (combine t n w) := by
  let i := Shield.choose t (n+1) (slot w n false)
  have a : table t n w i false false≠table t n w i false true :=
    (Shield.timely (Shield.possible t (n+1) (slot w n false))).2
  unfold combine offset
  dsimp only
  split
  · exact converted (table t n w i) (advance t n w) (table t n w (i+span n))
      (rotate t n w i) a (by assumption) (changed _ (twice t n w))
  exact needed (table t n w i) a (by assumption)

theorem bound : offset t n w<Shield.period (n+1)+span n := by
  have a := (Shield.timely (Shield.possible t (n+1) (slot w n false))).1
  unfold offset
  dsimp only
  split <;> omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
