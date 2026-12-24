import Rule30.QueueDialAnchorClock

/-! Launch a westbound comparison on each tick from the eastern
front. At each step read the current site then its western neighbor.
The reference for each side travels east from the age-zero comparison
on this very same field. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def site (a z : Nat) : Int := ↑a-↑(z/2:Nat)-↑(z%2:Nat)
def sample (x : Row) (a z : Nat) := run x (a+z/2) (site a z)
def differs (x : Row) (a z : Nat) := sample x a z != sample x 0 z

def found (x : Row) (a : Nat) : Nat → Bool
  | 0 => false
  | z+1 => found x a z || differs x a z

def flash (x : Row) (a z : Nat) := differs x a z && !found x a z

theorem eastbound (a z : Nat) :
    site (a+1) z=site a z+1 ∧ a+1+z/2=a+z/2+1 := by
  unfold site;omega

theorem westbound (a k : Nat) :
    site a (2*k)=↑a-↑k ∧ site a (2*k+1)=↑a-↑k-1 := by
  unfold site;omega

theorem baseline (x : Row) (a z : Nat) :
    sample x a z=frame (frame x a) (z/2) (-↑z) := by
  rw [←Ruler.add,sample]
  unfold frame site;congr 1;omega

theorem changed (x : Row) (a z : Nat) :
    differs x a z=true ↔
    frame (frame x a) (z/2) (-↑z)≠frame x (z/2) (-↑z) := by
  rw [differs,baseline,baseline,Ruler.origin];simp

theorem earlier (x : Row) (a z : Nat) :
    found x a z=true ↔ ∃r,r<z ∧ differs x a r=true := by
  induction z with
  | zero => simp [found]
  | succ z ih =>
    rw [found,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨r,h,g⟩|g)
      · exact ⟨r,by omega,g⟩
      exact ⟨z,by omega,g⟩
    rintro ⟨r,h,g⟩
    by_cases e : r=z
    · subst r;exact .inr g
    exact .inl ⟨r,by omega,g⟩

theorem quiet (x : Row) (z : Nat) : flash x 0 z≠true := by simp [flash,differs]

theorem emits (w : Word) (a i k : Nat) (g : a=2^i*(2*k+1)) (z : Nat) :
    flash (seed w) a z=true ↔ z=depth w i := by
  have h := (changed (seed w) a (depth w i)).mpr (timing w a i k g _).1
  have l (r : Nat) (e : differs (seed w) a r=true) : depth w i≤r := by
    apply Nat.le_of_not_gt
    intro y
    exact ((changed _ _ _).mp e) ((timing w a i k g _).2 _ (by omega))
  rw [flash,Bool.and_eq_true,(show ∀b : Bool,(!b)=true ↔ b≠true by decide),ne_eq,earlier]
  constructor
  · rintro ⟨e,n⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt fun y => n ⟨_,y,h⟩) (l z e)
  rintro rfl
  exact ⟨h,fun ⟨r,j,e⟩ => Nat.not_le.mpr j (l _ e)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
