import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcPick

/-! The memory at 118 receives a first controlled XOR from 30.
All action signals during the hold are shared by the two inputs.
At relaunch the sender can still be read with one common XOR. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair Contact)
open Trio (bit)

def initial (b : Nat) := bit (input false) 30 (b-43)

def old (b : Nat) := bit (input false) 118 b

def drive (b : Nat) := source (input false) b 118

def carry (b u : Nat) := bit (input false) 118 (b+1) ^^ bit (input false) 118 u

variable {b u n : Nat}

theorem first (l : 1<n) (z : thresholdAt n+43≤b)
    (e : Held (input false) 118 4 b u) (q : Bool) :
    let v := b-43
    v+43=b ∧ Contact (input q) 30 118 v 43 (q ^^ initial b) (old b)
      (initial b ^^ drive b) := by
  have r : thresholdAt n≤b-43 := by omega
  have a := low false l
  have w := hit a (show thresholdAt n≤b by omega) e.split q
  have f := (a.left _ r).flip
  rw [shift] at f
  have y : bit (input q) 30 (b-43)=(q ^^ initial b) := by
    cases q with
    | false => rw [Bool.false_xor];rfl
    | true => rw [Bool.true_xor];exact f
  refine ⟨Nat.sub_add_cancel (by omega),Rail.realize (low q l) r (by decide)
    ⟨y,?_⟩⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega),←Bool.xor_assoc,Bool.xor_assoc q,
    Bool.xor_self,Bool.xor_false]
  exact ⟨w.1,w.2.2.1⟩

theorem action (e : Held (input false) 118 4 b u) (r : Nat) (l : b<r) (c : r<u) :
    source (input false) r 118=source (input true) r 118 := by
  have g := e.same r l c
  rw [source,source,shift] at g
  exact g

theorem retainedValue (e : Held (input false) 118 4 b u) (q : Bool) :
    bit (input q) 118 u=(bit (input q) 118 (b+1) ^^ carry b u) := by
  have f := mask e u e.before (Nat.le_refl _)
  simp only [bit,shift] at f
  cases q with
  | false => rw [carry,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  | true =>
    simp only [bit,carry]
    rw [f,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem fresh (l : 1<n) (z : thresholdAt n+43≤b)
    (e : Held (input false) 118 4 b u) (q : Bool) :
    bit (input q) 118 (b+1)=(old b ^^ (q ^^ drive b)) ∧
    bit (input q) 118 u=(old b ^^ (q ^^ drive b) ^^ carry b u) := by
  have g := (hit (low false l) (show thresholdAt n≤b by omega) e.split q).2.2.2
  rw [retainedValue e q,g]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
