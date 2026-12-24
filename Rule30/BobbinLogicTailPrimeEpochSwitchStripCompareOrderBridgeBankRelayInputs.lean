import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayCascade

/-! A physically initialized rank-one row supplies all four input
pairs to the cascade. Both coordinates remain jointly free at
every subsequent time, including just after the first write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (ray)

def supplied (f : Bool → Bool → Row) (t : Nat) :=
  ∀q r : Bool,installed (f q r) t 1 (slot empty 0 q) r

private theorem earliest : ready seed 0=116 := by
  have eqn (k : Nat) : ready seed k=(tap k-1)*span k := rfl
  rw [eqn,Shield.firstRank]
  rfl

private theorem up (k : Nat) {s m : Nat} (e : ready seed k=m) (f : tap k=30)
    (h : (Shield.pack m).testBit 30=true) (l : m≤s) : ray seed s 31=true := by
  induction l with
  | refl =>
    have b := Shield.packed m 30
    rw [show (↑(30:Nat):Int)+1=31 by decide] at b
    exact b.trans h
  | step l ih =>
    rename_i s
    have g : ray seed s (↑(tap k)-1)=false := (clock defect k).guard
      (Nat.le_trans (Nat.le_of_eq e) l)
    rw [f] at g
    rw [Carrier.advance,ih,localRule,Bool.or_true,show (31:Int)-2=↑(30:Nat)-1 by decide,g]
    rfl

theorem ground {x : Row} {t : Nat} {q r : Bool}
    (h : installed x t 1 (slot empty 0 q) r) : installed x t 0 empty q := by
  have a := lower h 0 (by decide)
  rw [slot,if_neg (by omega)] at a
  have b := enough t 1 (slot empty 0 q)
  have z : tap 0<tap 1 := taller defect (by decide)
  refine ⟨?_,a,?_⟩
  · have c : phase t 1 (slot empty 0 q)%4=phase t 0 empty%4 :=
      (congruent _ _ _).trans (congruent _ _ _).symm
    have d := Nat.le_trans (settled defect (by decide : 0≤1)) b
    have g := same c d (enough _ _ _) (fun _ l => by omega)
    exact fun j l => (h.1 _ (by omega)).trans (g j l)
  rw [Shield.firstRank,h.1 _ (by rw [Shield.secondRank];omega),
    show (↑(30:Nat):Int)+1=31 by decide]
  exact up 0 earliest Shield.firstRank (by decide +kernel) (Nat.le_trans (Nat.le_of_eq earliest.symm)
    (Nat.le_trans (settled defect (by decide : 0≤1)) b))

variable {f : Bool → Bool → Row} {t : Nat}

theorem covers (h : supplied f t) (u : Nat) (a b : Bool) :
    ∃q r : Bool,ray (f q r) (t+u) 30=a ∧ ray (f q r) (t+u) 118=b := by
  let q := a ^^ get (f false false) t 0 u
  let r := b ^^ get (f q false) t 1 u
  have g := persist (ground (h q r)) (ground (h false false)) u
  have z := persist (h q r) (h q false) u
  have bit (x y c : Bool) (e : (x ^^ y)=(c ^^ y ^^ false)) : x=c := by
    rw [Bool.xor_false,Bool.xor_left_inj] at e
    exact e
  have q0 := bit _ _ a g
  have r0 := bit _ _ b z
  rw [get,Shield.firstRank] at q0
  rw [get,Shield.secondRank] at r0
  exact ⟨q,r,q0,r0⟩

theorem pins (d : Nat) : supplied (fun q r => deepRow d 1 (slot empty 0 q) r)
    (Deep.path Deep.origin d).time := fun q r => recovered d 1 (slot empty 0 q) r

theorem counts (a b : Nat) (l : a<b) (d : Nat) :
    supplied (countInput a b d 0 empty) (route (clockPort a b) d).time := by
  intro q r
  cases r with
  | true =>
    rw [countInput,if_pos rfl]
    have h := compared a b d 1 (slot empty 0 q)
    rw [decide_eq_true (by omega)] at h
    exact h
  | false =>
    rw [countInput,if_neg (by decide)]
    have h := compared b a d 1 (slot empty 0 q)
    rw [decide_eq_false (by omega),show clockPort b a=clockPort a b from samePort b a] at h
    exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
