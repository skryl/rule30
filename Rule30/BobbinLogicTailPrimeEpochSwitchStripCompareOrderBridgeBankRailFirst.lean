import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTower

/-! Uniform trajectory and sign for all independent inputs on the
known taps 30 and 118. The signal starts 43 ticks before the contact
at 116. One tick later it changes or retains the bit on 118. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (ray)
open Trio (bit)

def depart (t : Nat) (w : Nat → Bool) (k : Nat) := Shield.visit t 0 w k-43

def correction (t : Nat) (w : Nat → Bool) (k : Nat) :=
  let s := phase t 0 w
  ray seed s (tap 0) ^^ ray seed (s+(depart t w k-t)) (tap 0)

def sign (t : Nat) (w : Nat → Bool) (k : Nat) :=
  correction t w k ^^ Shield.decision t 0 w

theorem first {x : Row} {t : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t 0 w q) (k : Nat) :
    let u := depart t w k
    let s := Shield.visit t 0 w k
    u+43=s ∧ Contact x 30 118 u 43 (q ^^ correction t w k)
      (bit x 118 s) (sign t w k) := by
  have f := Shield.firstPair h k
  have g : t+1632+8*k≤Shield.visit t 0 w k := f.1
  have d : depart t w k+43=Shield.visit t 0 w k := by unfold depart;omega
  have a : bit x 30 (depart t w k)=(q ^^ correction t w k) := by
    have y := Bank.polarity h (depart t w k-t)
    unfold get at y
    rw [Nat.add_sub_of_le (by omega)] at y
    rw [bit,←Shield.firstRank]
    exact y
  have c : source x (depart t w k+43) 118=((q ^^ correction t w k) ^^ sign t w k) := by
    rw [d,sign,Bool.xor_assoc,←Bool.xor_assoc (correction t w k),Bool.xor_self,Bool.false_xor]
    exact f.2.2.2.1
  have z : ray x (depart t w k+43) (↑(118:Nat)-1)=false := by
    rw [d];exact f.2.2.1
  have b : bit x 118 (depart t w k+43)=bit x 118 (Shield.visit t 0 w k) := by rw [d]
  obtain ⟨e,o⟩ := transfer (by decide : 118=30+2*43+2) a z b c
  refine ⟨d,⟨a,b,c⟩,z,e,?_,o⟩
  dsimp only
  rw [d,sign,Bool.xor_assoc q,←Bool.xor_assoc (correction t w k),Bool.xor_self,Bool.false_xor]
  exact f.2.2.2.2.1

theorem all {f : Bool → Bool → Row} {t : Nat} (g : Relay.supplied f t) (k : Nat) :
    let w := Relay.empty
    let u := depart t w k
    ∀a b : Bool,∃q r : Bool,Contact (f q r) 30 118 u 43 a b (sign t w k) := by
  dsimp only
  intro a b
  let s := Shield.visit t 0 Relay.empty k
  let q := a ^^ correction t Relay.empty k
  let r := b ^^ get (f q false) t 1 (s-t)
  have h := first (Relay.ground (g q r)) k
  have c : t≤s := by unfold s Shield.visit;omega
  have z := persist (g q r) (g q false) (s-t)
  have old : get (f q r) t 1 (s-t)=b := by
    rw [Bool.xor_false] at z
    exact Bool.xor_left_inj.mp z
  rw [get,Nat.add_sub_of_le c,Shield.secondRank] at old
  have y : bit (f q r) 118 s=b := old
  have a0 : (q ^^ correction t Relay.empty k)=a := by
    unfold q
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have e := h.2
  rw [a0,y] at e
  exact ⟨q,r,e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
