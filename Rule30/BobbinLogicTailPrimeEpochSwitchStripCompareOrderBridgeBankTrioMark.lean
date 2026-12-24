import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioTransmit

/-! A bounded search for the first update of a nonlinear block
which toggles the target, but holds on the corresponding opposite
value of the middle operand. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

def Mark (x : Row) (k p t : Nat) :=
  parity (pulse x k) t p=true ∧ pulse x k t=true ∧ pulse x k (t+(p+p))=false

def probe (x : Row) (k p t : Nat) :=
  let f := fun u => Carrier.sample x u (↑k-2)
  parity f t p && f t && !f (t+(p+p))

def search (x : Row) (k p t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => if probe x k p t then t else search x k p (t+1) n

theorem reads (x : Row) (k p t : Nat) : probe x k p t=true ↔ Mark x k p t := by
  simp [probe,Mark,parity,Carrier.sample_eq,pulse,source,and_assoc]

variable {x : Row} {s i j k p u : Nat}

theorem turn (a : Window x s i j k p) (l : s≤u) :
    parity (pulse x k) (u+p) p=parity (pulse x k) u p := by
  rw [parity,parity,show u+p+p=u+(p+p) by omega,
    show u+(p+p)+(p+p)=u+cycle p by unfold cycle;omega,pulseAgain a l]
  exact (show ∀a b c d : Bool,odd b c d a=odd a b c d by decide) _ _ _ _

private theorem somePair (a b c d : Bool) (z : odd a b c d=true) :
    (a=true ∧ c=false) ∨ (b=true ∧ d=false) ∨ (c=true ∧ a=false) ∨
      (d=true ∧ b=false) :=
  (show ∀a b c d : Bool,odd a b c d=true →
     (a=true ∧ c=false) ∨ (b=true ∧ d=false) ∨ (c=true ∧ a=false) ∨
     (d=true ∧ b=false) by decide) _ _ _ _ z

theorem existsMark (a : Window x s i j k p) (l : s≤u) :
    ∃v : Nat,u≤v ∧ v<u+cycle p ∧ Mark x k p v := by
  obtain ⟨v,lo,hi,z⟩ := witness a l
  have r := Nat.le_trans l lo
  have g := a.positive
  have h1 := (turn a r).trans z
  have h2 := (turn a (u:=v+p) (by omega)).trans h1
  have h3 := (turn a (u:=v+p+p) (by omega)).trans h2
  rw [show v+p+p+p=v+p+(p+p) by omega] at h3
  rw [show v+p+p=v+(p+p) by omega] at h2
  unfold cycle
  rcases somePair _ _ _ _ z with f|f|f|f
  · exact ⟨v,lo,by omega,z,f⟩
  · exact ⟨v+p,by omega,by omega,h1,f⟩
  · refine ⟨v+(p+p),by omega,by omega,h2,f.1,?_⟩
    rw [show v+(p+p)+(p+p)=v+cycle p by unfold cycle;omega,pulseAgain a r]
    exact f.2
  refine ⟨v+p+(p+p),by omega,by omega,h3,f.1,?_⟩
  rw [show v+p+(p+p)+(p+p)=v+p+cycle p by unfold cycle;omega,
    pulseAgain a (u:=v+p) (by omega)]
  exact f.2

theorem finds {n : Nat} (h : ∃v : Nat,u≤v ∧ v<u+n ∧ Mark x k p v) :
    let t := search x k p u n
    u≤t ∧ t<u+n ∧ Mark x k p t := by
  induction n generalizing u with
  | zero => obtain ⟨v,g,w,_⟩ := h;omega
  | succ n ih =>
    dsimp only
    rw [search]
    split
    · exact ⟨Nat.le_refl _,by omega,(reads _ _ _ _).mp (by assumption)⟩
    rename_i bad
    obtain ⟨v,g,w,z⟩ := h
    have a : u≠v := by rintro rfl;exact bad ((reads _ _ _ _).mpr z)
    obtain ⟨lo,hi,d⟩ := ih (u:=u+1) ⟨v,by omega,by omega,z⟩
    exact ⟨by omega,by omega,d⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
