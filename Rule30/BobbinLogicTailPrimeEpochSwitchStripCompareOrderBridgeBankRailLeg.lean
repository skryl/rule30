import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailDepart

/-! On the nominal history and the four synchronized variants,
the earlier write supplies a literal operand of the new update. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Trio (bit)

def arrival (x : Row) (t n m w : Nat) := launch x t n m w+distance x t n m

def Leg (x : Row) (t n m w : Nat) :=
  let i := dest x t n
  let j := dest x t m
  let u := launch x t n m w
  let d := distance x t n m
  let v := arrival x t n m w
  let sign := polarity x t n m w
  compatible x t n m ∧ j=i+2*d+2 ∧
    fromTime x t n≤w ∧ w+1≤u ∧ fromTime x t m≤v ∧
    Contact x i j u d (bit x i u) (bit x j v) sign ∧
    bit x j (v+1)=(bit x j v ^^ (bit x i (w+1) ^^ (drift x i w u ^^ sign))) ∧
    stored x (fromTime x t n) i j (span n) (span m) d w u sign

variable {x : Row} {t n m w r : Nat} {a : Nat → Bool} {q : Bool}

theorem carry (h : installed x t r a q) (g : compatible x t n m) (b : fromTime x t n≤w) :
    Leg x t n m w := by
  let u := launch x t n m w
  let i := dest x t n
  let j := dest x t m
  let d := distance x t n m
  let sign := polarity x t n m w
  have z := spacing h g
  have e := positions h g.1
  have y := departure h g w
  have c : fromTime x t m≤u := Nat.le_trans (Nat.le_max_right _ _) y.1
  have f : inputs x i j u d (bit x i u) (bit x j (u+d)) sign := by
    refine ⟨rfl,rfl,?_⟩
    change source x (u+d) j=(bit x i u ^^ (bit x i u ^^ source x (u+d) j))
    rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have contact := realize e c z f
  have pc := line e c z y.2.2
  refine ⟨g,z,b,Nat.le_trans (Nat.le_max_left _ _) y.1,Nat.le_trans c (Nat.le_add_right _ _),
    contact,?_,remember (fun s l => active h n s l) (lapse n) pc b⟩
  exact contact.write.trans (by
    change (bit x j (u+d) ^^ (bit x i u ^^ sign))=
      (bit x j (u+d) ^^ (bit x i (w+1) ^^ (drift x i w u ^^ sign)))
    unfold drift
    rw [Bool.xor_assoc (bit x i (w+1)),←Bool.xor_assoc (bit x i (w+1)),Bool.xor_self,Bool.false_xor])

theorem Leg.after (l : Leg x t n m w) :
    w<arrival x t n m w ∧ fromTime x t m≤arrival x t n m w := by
  have g : w+1≤launch x t n m w := l.2.2.2.1
  exact ⟨Nat.le_trans g (Nat.le_add_right _ _),l.2.2.2.2.1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
