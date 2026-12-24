import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTrain

/-! A previously written bit survives the wait before departure.
Its phase correction is common to all four contacts, so the
earlier result and later old target are independent operands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (Agree ray)
open Trio (bit)

def drift (x : Row) (i w u : Nat) := bit x i (w+1) ^^ bit x i u

def stored (x : Row) (s i j p h d w u : Nat) (sign : Bool) :=
  ∀q r : Bool,∃v : Nat,choices p h v ∧
    ∀k : Nat,
      let z := v+(h+h)*k
      tracking x s i z (bit x i (w+1) ^^ q) ∧
      source x (w+z) i=source x w i ∧ bit x i (w+z+1)=q ∧
      Contact x i j (u+z) d (q ^^ drift x i w u) r sign ∧
      bit x j (u+z+d+1)=(r ^^ (q ^^ (drift x i w u ^^ sign)))

variable {x : Row} {s a i j p h u d v w : Nat} {q r sign : Bool}

theorem prior (c : ∀t : Nat,a≤t → Active x t i p) (l : 0<p)
    (b : tracking x s i v q) : tracking x a i v q := by
  intro t g
  have e (m : Nat) (z : a≤m) :
      Agree i (ray x (m+(p+p)*s)) (ray x m) :=
    (returns (c m z) (c (m+p) (by omega))).times s
  have m : s≤(p+p)*s := by
    have r := Nat.mul_le_mul_right s (show 1≤p+p by omega)
    omega
  have f := b (t+(p+p)*s) (by omega)
  rw [show t+(p+p)*s+v=t+v+(p+p)*s by omega] at f
  have y := e (t+v) (by omega)
  refine ⟨fun k z => (y _ (by omega)).symm.trans
    ((f.1 _ z).trans (e t g _ (by omega))),?_⟩
  rw [bit,bit,←y _ (by omega)]
  have z := f.2
  rw [bit,bit,e t g _ (by omega)] at z
  exact z

theorem waiting (g : tracking x s i v (bit x i (w+1) ^^ q)) (b : s≤w) :
    source x (w+v) i=source x w i ∧ bit x i (w+v+1)=q := by
  refine ⟨(g w b).1 _ (by omega),?_⟩
  rw [show w+v+1=w+1+v by omega,(g (w+1) (by omega)).2,←Bool.xor_assoc,
    Bool.xor_self,Bool.false_xor]

theorem remember (c : ∀t : Nat,a≤t → Active x t i p) (l : 0<p)
    (g : train x s i j p h d u sign) (b : a≤w) : stored x a i j p h d w u sign := by
  intro q r
  obtain ⟨v,f,y⟩ := g (q ^^ drift x i w u) r
  refine ⟨v,f,?_⟩
  intro k
  obtain ⟨z,o⟩ := y k
  have same : (bit x i u ^^ (q ^^ drift x i w u))=(bit x i (w+1) ^^ q) := by
    unfold drift
    exact (show ∀a b c : Bool,(a ^^ (b ^^ (c ^^ a)))=(c ^^ b) by decide) _ _ _
  rw [same] at z
  have e := prior c l z
  have n := waiting e b
  exact ⟨e,n.1,n.2,o,o.write.trans (by rw [Bool.xor_assoc q])⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
