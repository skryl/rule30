import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnLoad

/-! The calculated value of C and the comparison just written
into D jointly control the operation on F in the following cycle. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return

def bit (x : Row) (n i : Nat) := sample x n 0 (-26-↑i)

theorem direct (x : Row) (n i : Nat) :
    bit x n i=Bridge.east x (4096*n) (-26-↑i) := by
  rw [bit,rayAt]
  simp [Carrier.ray,Rule30.run]

variable {x : Row} {a b c d e f : Bool}

theorem installed (h : Full x a b c d e f) (n : Nat) :
    Full (Bridge.east x (4096*n)) a b (bit x n 0) (bit x n 1) (bit x n 2) (bit x n 3) := by
  have u : ∃p q r s,Full (Bridge.east x (4096*n)) a b p q r s := by
    induction n with
    | zero => rw [Nat.mul_zero,Bridge.zero];exact ⟨c,d,e,f,h⟩
    | succ n ih =>
      obtain ⟨p,q,r,s,k⟩ := ih
      rw [Nat.mul_succ,← Bridge.add]
      exact ⟨_,_,_,_,advance k⟩
  obtain ⟨p,q,r,s,k⟩ := u
  obtain ⟨u,v,w,z⟩ := pins k
  rw [direct,direct,direct,direct]
  rw [← u,← v,← w,← z] at k
  exact k

theorem run (h : Full x a b c d e f) (n : Nat) :
    bit x (n+1) 0=sample x n 13 0 ∧
    bit x (n+1) 1=(bit x n 1 ^^ sample x n 9 0) ∧
    bit x (n+1) 2=next a b (bit x n 2) ∧
    bit x (n+1) 3=(bit x n 3 ^^ drive a b (bit x n 0) (bit x n 1) (bit x n 2)) := by
  have s := installed h n
  obtain ⟨_,_,q,r⟩ := series (ready s)
  have g := advance s
  rw [Bridge.add,← Nat.mul_succ] at g
  have k := pins g
  rw [rayAt,rayAt,q,r,direct x (n+1),direct x (n+1),direct x (n+1),direct x (n+1)]
  exact k

theorem controlled {c d e f : Bool} (h : Full x false false c d e f) (n : Nat) :
    bit x (n+2) 3=(bit x (n+1) 3 ^^
      (sample x n 13 0 && (bit x n 1 ^^ sample x n 9 0))) := by
  rw [(run h (n+1)).2.2.2,(run h n).1,(run h n).2.1]
  rfl

theorem branches (h : Full x a b c d e f) (n : Nat) :
    bit x (n+2) 3=(bit x (n+1) 3 ^^
      drive a b (sample x n 13 0) (bit x n 1 ^^ sample x n 9 0) (next a b (bit x n 2))) := by
  rw [(run h (n+1)).2.2.2,(run h n).1,(run h n).2.1,(run h n).2.2.1]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
