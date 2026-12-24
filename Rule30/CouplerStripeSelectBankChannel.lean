import Rule30.CouplerStripeSelectBankLead
import Rule30.CouplerStripeBankDegreeTower

/-! Choose one of four short delays. At the time of contact
the receiving pulse has odd parity over all lower assignments.
Neither the program's computed result nor any operand selects
the delay. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
open Gate (Op)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Rule30.WriteChain.Bank

def lag (n : Nat) := 7*(4-Degree.choose 0 n)%28

def date (xs : List Op) (n : Nat) := lag n+time xs

def source (xs : List Op) (n : Nat) := raw (program xs) (lag n)

def origin (xs : List Op) (n : Nat) := start (program xs) (lag n)

theorem tune (xs : List Op) (n : Nat) :
    lag n≤21 ∧ date xs n%7=0 ∧ date xs n%4=Degree.choose 0 n%4 := by
  have h := (Degree.picked 0 n).1
  have e := aligned xs
  have k : Gate.elapsed xs%4=0 := by
    clear h e
    induction xs with
    | nil => rfl
    | cons a ys ih =>
      rw [Gate.elapsed]
      cases a with
      | put i r => rw [Gate.ticks,delay];omega
      | recall i j p => rw [Gate.ticks,Return.wait,delay,delay];omega
      | combine i j r f => rw [Gate.ticks,delay,delay];omega
  unfold date lag
  omega

theorem before (xs : List Op) (n : Nat) (b : Bool) (t : Nat)
    (l : t<date xs n) : line (source xs n b) 0 t=line (source xs n false) 0 t := by
  by_cases u : t<lag n
  · have h := Gate.positive (program xs)
    have e (j : Int) (a : 1≤j) (p : j≤2) :
        right (source xs n b) t j=right (source xs n false) t j := by
      have v : j+2*↑t<start (program xs) (lag n) := by unfold start;omega
      rw [source,rawBefore _ _ _ _ _ (by omega) v,rawBefore _ _ _ _ _ (by omega) v]
    rw [direct,direct]
    exact Prod.ext (e _ (by decide) (by decide)) (e _ (by decide) (by decide))
  have z := still xs (padding xs) (prepared _ (lag n) b) (prepared _ (lag n) false)
    (t-lag n) (by change t-lag n<time xs;unfold date at l;omega)
  rw [direct,direct,←Switch.Register.add,←Switch.Register.add,
    show lag n+(t-lag n)=t by omega] at z
  rw [direct,direct]
  exact z

def channel (xs : List Op) (n : Nat) : Channel :=
  ⟨date xs n,0,line (source xs n false) 0,(tune xs n).2.1⟩

theorem received (xs : List Op) (n : Nat) (b : Bool) :
    Command (right (source xs n b) (date xs n)) 1 (Gate.follow xs b) ∧
    Window (right (source xs n b) (date xs n)) 1 (!Gate.follow xs b) (!Gate.follow xs b) := by
  rw [date,Switch.Register.add]
  exact finished xs (prepared _ _ _)

theorem arrives (xs : List Op) (n : Nat) (b : Bool) :
    (channel xs n).receives (source xs n b) (Gate.follow xs b) := by
  refine ⟨before xs n b,?_⟩
  have e := (received xs n b).1
  change line (source xs n b) 0 (date xs n)=(Gate.follow xs b,true)
  rw [direct]
  exact Prod.ext e.1 e.2

end Rule30.WriteChain.Select.Bank
