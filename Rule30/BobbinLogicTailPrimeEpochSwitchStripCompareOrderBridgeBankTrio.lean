import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain

/-! Every three consecutive clock ranks on a single orbit supply
a recurring write with two controls. Work at actual tap addresses,
which may depend on the orbit beyond the installed prefix. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
open Carrier (ray Agree)

structure Window (x : Row) (s i j k p : Nat) : Prop where
  first : i<j
  second : j<k
  positive : 0<p
  low : ∀t : Nat,s≤t → Active x t i p
  mid : ∀t : Nat,s≤t → Active x t j (p+p)
  high : ∀t : Nat,s≤t → Active x t k ((p+p)+(p+p))

variable {x : Row} {s i j k p t n : Nat} {w : Nat → Bool} {q : Bool}

theorem readyAt (h : installed x t n w q) (u : Nat) :
    Window x (fromTime x t (u+2)) (dest x t u) (dest x t (u+1)) (dest x t (u+2)) (span u) := by
  have a (v : Nat) (l : v≤u+2) : fromTime x t v≤fromTime x t (u+2) :=
    Nat.add_le_add_left (settled (alignedRow h) l) _
  refine ⟨deeper h _,deeper h _,lapse _,?_,?_,?_⟩
  · exact fun t g => active h u t (Nat.le_trans (a _ (by omega)) g)
  · rw [←double]
    exact fun t g => active h (u+1) t (Nat.le_trans (a _ (by omega)) g)
  rw [←double,←double]
  exact fun t g => active h (u+2) t g

def pulse (x : Row) (k t : Nat) := source x t k

def bit (x : Row) (k t : Nat) := ray x t k

def cycle (p : Nat) := (p+p)+(p+p)

theorem pulseAgain (a : Window x s i j k p) {u : Nat} (l : s≤u) :
    pulse x k (u+cycle p)=pulse x k u :=
  (a.high u l).lower _ (by omega)

theorem lowAgain (a : Window x s i j k p) {u : Nat} (l : s≤u) :
    bit x i (u+cycle p)=bit x i u ∧ bit x j (u+cycle p)=bit x j u := by
  have b := a.first
  have c := a.second
  exact ⟨(a.high u l).lower _ (by omega),(a.high u l).lower _ (by omega)⟩

theorem highFlip (a : Window x s i j k p) {u : Nat} (l : s≤u) :
    bit x k (u+cycle p)=(!bit x k u) := (a.high u l).flip

theorem operation (a : Window x s i j k p) {u : Nat} (l : s≤u) :
    bit x k (u+1)=(bit x k u ^^ pulse x k u) := (a.high u l).write

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
