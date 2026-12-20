import Rule30.BobbinRelayBankFour

/-!
Link the transfer calculation to an actual forward observation. The
precondition is a local return at the fourth following tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

def pair (x : Row) (t : Nat) (j : Int) : Wire :=
  (cell x t j, cell x t j || cell x t (j+1))

def atRay (x : Row) (t : Nat) (j : Int) : Signal :=
  (pair x (t+3) j,pair x (t+2) j,pair x (t+1) j,pair x t j)

theorem wire (x : Row) (t : Nat) (j : Int) :
    push (cell x (t+1) j) (pair x t (j+1)) = pair x t j := by
  simp only [push,pair,tick,show j+1+1=j+2 by omega,
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def Returned (x : Row) (t : Nat) := ∀ j : Int, 0 ≤ j → cell x (t+4) j = x j

theorem sectionStep {x : Row} {t : Nat} (h : Returned x t) {j : Int} (lo : 0 ≤ j) :
    atRay x t j = lower (x j) (atRay x t (j+1)) := by
  rw [← h j lo]
  unfold atRay lower
  simp only
  rw [wire x (t+3),show (pair x (t+3) j).1 = cell x (t+3) j from rfl,
    wire x (t+2),show (pair x (t+2) j).1 = cell x (t+2) j from rfl,
    wire x (t+1),show (pair x (t+1) j).1 = cell x (t+1) j from rfl,
    wire x t]

theorem sectionRun {x : Row} {t : Nat} (h : Returned x t) {j : Int} (lo : 0 ≤ j)
    {m n : Nat} (code : ∀ i : Nat, i < n → x (j+i) = m.testBit i) :
    atRay x t j = sweep m n (atRay x t (j+n)) := by
  induction n generalizing j m with
  | zero => simp [sweep]
  | succ n ih =>
    have higher (i : Nat) (hi : i < n) :
        x (j+1+i) = (m >>> 1).testBit i := by
      rw [Nat.testBit_shiftRight,← code _ (by omega)]
      congr 1
      omega
    rw [sectionStep h lo,ih (by omega) higher,sweep,← code 0 (by omega),
      show j+1+n=j+↑(n+1:Nat) by omega]
    simp

theorem relay {x : Row} {t : Nat} (h : Returned x t) {j : Int} (lo : 0 ≤ j)
    {d : Nat} {s : State} (empty : ∀ k, j ≤ k → k < j + 6*d → x k = false)
    (recv : atRay x t (j + 6*d) = incoming s) :
    atRay x t j = incoming s := by
  induction d generalizing j with
  | zero => simpa using recv
  | succ d ih =>
    have e : atRay x t (j+6) = incoming s := by
      apply ih (by omega)
      · exact fun k l r => empty k (by omega) (by omega)
      rwa [show j+6+6*d = j+6*↑(d+1:Nat) by omega]
    have raw (i : Nat) (hi : i < 6) : x (j+i) = (0:Nat).testBit i := by
      rw [empty _ (by omega) (by omega)]
      simp
    rw [sectionRun h lo raw,show j+↑(6:Nat)=j+6 by omega,e,gap]

theorem readPair {x : Row} {t : Nat} (h : Returned x t) {j : Int} (lo : 3 ≤ j)
    {s : State} (empty : ∀ k, j-3 ≤ k → k < j → x k=false)
    (recv : atRay x t j = incoming s) :
    (cell x t (j-3),cell x t j) = bits s := by
  have raw (i : Nat) (hi : i < 3) : x (j-3+i) = (0:Nat).testBit i := by
    rw [empty _ (by omega) (by omega)]
    simp
  change ((atRay x t (j-3)).2.2.2.1,(atRay x t j).2.2.2.1) = _
  rw [sectionRun h (by omega) raw,show j-3+↑(3:Nat) = j by omega,recv,data]

theorem vacant {x : Row} {j : Int} (blank : ∀ i, j ≤ i → x i=false) (t : Nat) :
    atRay x t j = idle := by
  have high : Blank x (j-1) := fun i hi => blank i (by omega)
  have e (s : Nat) : pair x s j = zero := by
    rw [pair,front high s j (by omega),front high s _ (by omega)]
    rfl
  rw [atRay,e,e,e,e]; rfl

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
