import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerAlternate

/-! Locate a literal one-tick hold versus invert at the
receiver. Both traces have the same receiver history up to
that tick, the middle cell is zero on each and the left
control bits differ. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)

def control (x : Row) (p n t : Nat) := ray x t (↑(rank x p (n+1))-2)

def update (x : Row) (p n t : Nat) :=
  ray x t (↑(rank x p (n+1))-1)=false ∧
  get x p (t+1) (n+1)=(control x p n t ^^ get x p t (n+1))

structure Write (x : Row) (p n s t u : Nat) : Prop where
  related : partner x p n s t
  inside : u<width p n
  same : ∀w,w≤u → agrees x p n s t w
  left : update x p n (s+u)
  right : update x p n (t+u)
  commands : control x p n (s+u)≠control x p n (t+u)
  changes : ¬agrees x p n s t (u+1)
  ends : ¬agrees x p n s t (width p n)

variable {x : Row} {p n s t u : Nat}

theorem firstChange (r : partner x p n s t) (h : Base x p) :
    ∃u : Nat,Write x p n s t u := by
  obtain ⟨w,l,a,b⟩ := r.split
  have late : age x p (n+1)≤s ∧ age x p (n+1)≤t := by
    rcases r with v|v
    · exact ⟨v.first,v.second⟩
    exact ⟨v.second,v.first⟩
  have left : update x p n (s+w) := ⟨silent h _ (by omega),physical h _ (by omega)⟩
  have right : update x p n (t+w) := ⟨silent h _ (by omega),physical h _ (by omega)⟩
  refine ⟨w,r,l,a,left,right,?_,b,r.answer⟩
  intro e
  have d := a w (Nat.le_refl _)
  apply b
  rw [agrees,←Nat.add_assoc,←Nat.add_assoc,left.2,right.2,e]
  exact congrArg (fun z => control x p n (t+w) ^^ z) d

theorem Write.low (w : Write x p n s t u) (v : Nat) :
    Agree (↑(rank x p n)-1) (ray x (s+v)) (ray x (t+v)) := by
  rw [Carrier.add,Carrier.add]
  rcases w.related with r|r
  · exact r.lower.after v
  exact fun i a => (r.lower.after v i a).symm

theorem Write.high (w : Write x p n s t u) (h : Base x p) (v : Nat) :
    get x p (s+v) n≠get x p (t+v) n := w.related.different h v

theorem transfer (h : Base x p) (a : age x p (n+1)≤s) :
    ∃k u : Nat,(k=1 ∨ k=3) ∧ Write x p n s (atBlock p s n k) u := by
  obtain ⟨k,b,r⟩ := alternate h a
  obtain ⟨u,g⟩ := firstChange r h
  exact ⟨k,u,b,g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
