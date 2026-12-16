import Rule30.CouplerArchiveExclusion
import Rule30.CouplerArchiveNear

/-! A literal first match at one fixed physical site. The same
eight words work at every arrival depth, with arbitrary eastern
data. Their four distinguished samples identify the triple. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

variable {d e f : Bool}

def port (k : Nat) := position k+4
def Seen (x : Row) (k t : Nat) (a b c : Bool) :=
  Trace (run x t) (port k) (pulse a b c)

theorem arrival (h : Belt (station x k) a b c) : Seen x k (26*k) a b c := by
  intro t l
  have g := tone h t l
  rw [station,view_run,view] at g
  exact g

theorem previous (z : Seen x k t a b c) (l : t<26*k) :
    Trace (run (station x (t/26)) (t%26)) (4-13*↑(k-t/26:Nat)) (pulse a b c) := by
  intro r u
  rw [station,view_run,view_run,view,←run_add x,
    show 26*(t/26)+t%26=t by omega,
    show position (t/26)+(4-13*↑(k-t/26:Nat))=port k by unfold port position;omega]
  exact z _ u

theorem earliest {g h j : Bool} (l : Ready x a b c) (r : Belt (station x k) d e f)
    (z : Seen x k t g h j) : 26*k≤t := by
  by_cases p : 26*k≤t
  · exact p
  have y := arrival r
  exfalso
  by_cases u : 26*k≤t+60
  · have q : Trace (run (run x t) (26*k-t)) (port k) (pulse d e f) := by
      rw [←run_add,show t+(26*k-t)=26*k by omega]
      exact y
    exact overlap z (by omega) (by omega) q
  have v := previous z (by omega)
  by_cases m : k-t/26≤5
  · exact near (western l _) m (by omega) (by omega) v
  exact excluded v (far l _ (by omega))

def taps (v : Nat) := (v.testBit 66,v.testBit 70,v.testBit 78,v.testBit 86)
def reads (x : Row) (i : Int) := (run x 66 i,run x 70 i,run x 78 i,run x 86 i)

theorem unique : ∀a b c d e f : Bool,taps (pulse a b c)=taps (pulse d e f) →
    (a,b,c)=(d,e,f) := by decide +kernel

theorem values (z : Seen x k t a b c) : reads (run x t) (port k)=taps (pulse a b c) := by
  rw [reads,z 66 (by decide),z 70 (by decide),z 78 (by decide),z 86 (by decide)]
  rfl

theorem nor (z : Seen x k t a b c) : run x (t+67) (port k)=(!(a || b || c)) := by
  rw [run_add,z 67 (by decide)]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem same (g : Seen x k t a b c) (h : Seen x k t d e f) : (a,b,c)=(d,e,f) :=
  unique _ _ _ _ _ _ ((values g).symm.trans (values h))

theorem first (l : Ready x a b c) (n : Nat) :
    let k := 5+2*n
    Seen x k (26*k) a b c ∧
    (∀t d e f,Seen x k t d e f → 26*k≤t) ∧
    (∀d e f,Seen x k (26*k) d e f → (a,b,c)=(d,e,f)) ∧
    run x (26*k+67) (port k)=(!(a || b || c)) := by
  have r : Belt (station x (5+2*n)) a b c := alive l n
  have z := arrival r
  exact ⟨z,fun _ _ _ _ h=>earliest l r h,fun _ _ _ h=>same z h,nor z⟩

end Rule30.Coupler.Archive.Pickup
