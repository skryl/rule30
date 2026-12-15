import Rule30.CyclicBank

/-! Physical writes. At offset two, a pair of cells marks a low
or high emission. An adjacent bit is the occupancy flag. On
offsets four and five the station itself carries two successive
copies of the generated data bit. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def atSite (i : Int) (t : Nat) := 241-272*i+17*(t:Int)

def Writes (x : Row) (t : Nat) (j : Int) (a : Record) :=
  run x (t+2) (j-2)=(a.present && !a.high) ∧
  run x (t+2) j=(!(a.present && a.high)) ∧
  run x (t+2) (j+1)=a.present ∧
  run x (t+4) j=(a.present && a.high) ∧
  run x (t+5) j=(a.present && a.high)

private theorem gates (a : Record) :
    view 2 237 a=(a.present && !a.high) ∧
    view 2 239 a=(!(a.present && a.high)) ∧
    view 2 240 a=a.present ∧
    view 4 237 a=(a.present && a.high) ∧
    view 5 236 a=(a.present && a.high) := by
  cases a;decide +revert +kernel

theorem writes (s : Bank) (i : Int) (n : Nat) :
    Writes (row s) (17*n) (atSite i n) (s i) := by
  obtain ⟨a,b,c,d,e⟩ := gates (s i)
  unfold Writes atSite
  refine ⟨Eq.trans ?_ ((read s n i 2 237 (by decide)).trans a),
    Eq.trans ?_ ((read s n i 2 239 (by decide)).trans b),
    Eq.trans ?_ ((read s n i 2 240 (by decide)).trans c),
    Eq.trans ?_ ((read s n i 4 237 (by decide)).trans d),
    Eq.trans ?_ ((read s n i 5 236 (by decide)).trans e)⟩
  all_goals congr 1;omega

theorem port (s : Bank) (n : Nat) :
    Writes (row s) (272*n) 241 (s n) := by
  have e := writes s n (16*n)
  rw [show 17*(16*n)=272*n by omega,show atSite n (16*n)=241 by unfold atSite;omega] at e
  exact e

theorem translated (s : Bank) (n : Nat) (p : Int) :
    Writes (row s) (272*n) (241+272*p) (s (n-p)) := by
  have e := writes s (n-p) (16*n)
  rw [show 17*(16*n)=272*n by omega,
    show atSite (n-p) (16*n)=241+272*p by unfold atSite;omega] at e
  exact e

end Rule30.CyclicBank
