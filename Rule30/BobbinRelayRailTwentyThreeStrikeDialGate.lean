import Rule30.BobbinRelayRailTwentyThreeStrikeDialCycle

/-! Two fixed input polarities make the last update the exact Toffoli target update on three neighboring initial sites. With the enable bit set the earlier scheduled outputs have no dependence on the data. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial

def targetSign (n : Nat) (y : Row) := !target (blank n y false) (width n)

def dataSign (n : Nat) (y : Row) :=
  targetSign n y ^^ target (blank n y true) (width n) ^^ dataAt (blank n y true) (width n)

def install (n : Nat) (y : Row) (s a b : Bool) :=
  row n y s (a ^^ dataSign n y) (b ^^ targetSign n y)

variable {n j : Nat} {y : Row}

theorem literal (n : Nat) (y : Row) (s a b : Bool) :
    install n y s a b (pin 0)=s ∧
    install n y s a b (pin 0-1)=(a ^^ dataSign n y) ∧
    install n y s a b (pin 0-2)=(b ^^ targetSign n y) := by
  exact ⟨rfl,rfl,rfl⟩

theorem other (n : Nat) (y : Row) (s a b u v w : Bool)
    (j : Int) (l : j<pin 0-2 ∨ pin 0<j) :
    install n y s a b j=install n y u v w j := by
  unfold install row
  dsimp only
  split
  · rfl
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem sameBefore (h : Timed n y) (s a a' b : Bool) (l : j≤n) :
    target (install n y s a b) (width j) = target (install n y s a' b) (width j) := by
  rw [install,install,clean h _ _ _ _ l,clean h _ _ _ _ l]

theorem quiet (h : Timed n y) (a a' b : Bool) (l : j<n) :
    target (install n y true a b) (width j+1) =
    target (install n y true a' b) (width j+1) := by
  rw [update,update (install n y true a' b),sameBefore h true a a' b (Nat.le_of_lt l)]
  unfold install
  rw [stay h _ _ _ _ l,stay h _ _ _ _ l]
  simp

theorem controlled (h : Timed n y) (s a b : Bool) :
    target (install n y s a b) (width n+1) = (b ^^ (s && a)) := by
  unfold install
  rw [update,clean h _ _ _ _ (Nat.le_refl _),h.hit,(bits _ _ _ _ _ _).2]
  unfold dataSign targetSign
  cases s
  · simp
    exact (show ∀x b : Bool, (x != (b != x)) = b by decide) _ _
  · exact (show ∀x z p a b : Bool,
       ((z ^^ (b ^^ !x)) ^^ (((a ^^ (!x ^^ z ^^ p)) ^^ p) || !true)) =
       (b ^^ (true && a)) by decide) _ _ _ _ _

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
