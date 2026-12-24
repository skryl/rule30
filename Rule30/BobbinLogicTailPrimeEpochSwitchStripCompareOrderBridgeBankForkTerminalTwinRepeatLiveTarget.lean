import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveRun

/-! Each incoming visit prepares its entire local strip. The
selected target itself can hold an arbitrary phase bit. An idle
contact preserves this actual bit, also at the far address. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray)

def staged (x : Row) (q : Bool) := zone x (tape (ref q)) (↑(dest q)-1)

def phase (q : Bool) (t : Nat) := ray (tape (ref q)) t (dest q)

def value (q : Bool) (d : Bool) (t : Nat) := phase q t ^^ (phase q 0 ^^ d)

theorem stagedAt (c d : Bool) (e : Row) (n : Nat) :
    staged (board (pins c d e) (n+1)) (stored (nor c d) n) := by
  have h := ready c d e n
  have w := valid c d e n
  rw [release_eq] at w
  intro i l r
  by_cases z : i≤58287
  · exact h i l z
  have g := readAt w i.toNat 16 (by omega) (by omega) (by decide)
  rw [←Carrier.add] at g
  have f := g.trans (sample _ 1 _ (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0≤i)] at f
  rw [again]
  exact f

theorem complement (q : Bool) (t : Nat) : phase q (t+16)=(!phase q t) := by
  induction t with
  | zero => exact differ q
  | succ t ih =>
    have h : ray (tape (ref q)) (t+16) (↑(dest q)-2)=ray (tape (ref q)) t (↑(dest q)-2) := by
      have b := range q
      have f := period (verify _ _ _ (accepted q)) (dest q-2) 1 t (by omega)
      rw [show (↑(dest q-2):Int)=↑(dest q)-2 by omega] at f
      exact f
    unfold phase at *
    rw [show t+1+16=t+16+1 by omega,Carrier.advance _ (t+16),Carrier.advance _ t,
      h,guard,guard,ih]
    exact (show ∀a b : Bool,localRule a false (!b)=(!localRule a false b) by decide) _ _

theorem restored (q : Bool) (k : Nat) : phase q (32*k)=phase q 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 32*(k+1)=32*k+16+16 by omega,complement,complement,Bool.not_not,ih]

variable {x : Row} {q : Bool}

theorem incident (s : staged x q) (h : present x false) (t : Nat) (l : t≤span) :
    zone (ray x t) (ray (tape (ref q)) t) (↑(dest q)-1) := by
  apply step s
  intro u a
  have f := (samePrefix q).after u
  rw [holding h u (by omega),neutral,port,port,f _ (by decide),f _ (by decide)]

theorem live (s : staged x q) (h : present x false) (t : Nat) (l : t≤span) :
    ray x t (dest q)=value q (x (dest q)) t := by
  induction t with
  | zero =>
    change x (dest q)=(phase q 0 ^^ (phase q 0 ^^ x (dest q)))
    exact (show ∀u v : Bool,v=(u ^^ (u ^^ v)) by decide) _ _
  | succ t ih =>
    have w := incident s h t (by omega)
    have b := range q
    unfold value phase at *
    rw [Carrier.advance x t,Carrier.advance (tape (ref q)) t,
      w _ (by omega) (by omega),w (↑(dest q)-1) (by omega) (by omega),guard,
      ih (by omega),localRule,localRule,Bool.false_or,Bool.false_or,Bool.xor_assoc]

theorem preserved (s : staged x q) (h : present x false) :
    ray x span (dest q)=x (dest q) := by
  rw [live s h span (Nat.le_refl _),value,show phase q span=phase q 0 from restored q 85527]
  exact (show ∀u v : Bool,(u ^^ (u ^^ v))=v by decide) _ _

theorem retains (c d : Bool) (e : Row) (n : Nat) (l : turn (n+1)=false) :
    let x := pins c d e
    let j := dest (stored (nor c d) n)
    board x (n+2) j=board x (n+1) j := by
  have h := current c d e (n+1)
  rw [l] at h
  dsimp only
  rw [again _ (n+1)]
  exact preserved (stagedAt c d e n) h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
