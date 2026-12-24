import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioEntry

/-! A single autonomous history has an infinite series of nonlinear
writes with successive links. The observations require neither a
new eastern program nor a row modification between links. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

def series (x : Row) (t s : Nat) :=
  ∀m : Nat,
    let v := launch x t s m
    let v' := launch x t s (m+1)
    let j := dest x t (m+2)
    let k := dest x t (m+3)
    s+m≤v ∧ m+2≤j ∧ j<k ∧ Strike x t m v ∧
      ∃d : Nat,(d=span (m+2) ∨ d=3*span (m+2)) ∧ Link x j k v v' d true

def chain (x : Row) (t : Nat) (w : Nat → Bool) (q : Bool) :=
  dest x t 0=30 ∧ dest x t 1=118 ∧
  ∀r : Nat,
    let u := Relay.contact t w r
    let s := start x t w r
    let v := launch x t s 0
    Carrier.ray x t 30=q ∧
    bit x 118 (u+1)=(bit x 118 u ^^ (q ^^ Shield.decision t 0 w)) ∧
    (∃d : Nat,(d=8 ∨ d=24) ∧ Link x 118 (dest x t 2) u v d (q ^^ Shield.decision t 0 w)) ∧
    series x t s

theorem forever {x : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t n w q) (s : Nat) : series x t s := by
  intro m
  obtain ⟨a,b⟩ := unbounded h s m
  exact ⟨a,b,deeper h (m+2),launched h s m,step h s m⟩

theorem origin {x : Row} {t : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t 0 w q) : chain x t w q := by
  obtain ⟨i,j⟩ := positions h
  have a := h.2.1
  rw [Shield.firstRank] at a
  exact ⟨i,j,fun r => ⟨a,(Shield.firstPair h (r+1)).2.2.2.2.1,entry h r,forever h _⟩⟩

theorem counts (a b d : Nat) :
    chain (compare a b d 0 Relay.empty) (route (clockPort a b) d).time Relay.empty
      (decide (a≤b)) :=
  origin (compared a b d 0 Relay.empty)

theorem pins (d : Nat) (q : Bool) :
    chain (deepRow d 0 Relay.empty q) (Deep.path Deep.origin d).time Relay.empty q :=
  origin (recovered d 0 Relay.empty q)

theorem independent {f : Bool → Bool → Row} {t : Nat} (h : Relay.supplied f t) :
    (∀q r : Bool,chain (f q r) t Relay.empty q) ∧
    ∀u : Nat,∀a b : Bool,∃q r : Bool,
      bit (f q r) 30 (t+u)=a ∧ bit (f q r) 118 (t+u)=b :=
  ⟨fun q r => origin (Relay.ground (h q r)),Relay.covers h⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
