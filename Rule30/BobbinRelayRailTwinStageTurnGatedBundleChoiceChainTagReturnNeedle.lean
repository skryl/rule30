import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnChain
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSensor

/-!
The first moving probes meet at the start of the selected word.
Each path uses a constant stride or a finite repeating list of
strides. Coordinates are time and east light-ray index.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

namespace Needle
open Flow.Paths

variable {G D k m n : Nat}

def stamp (G r z : Nat) : Point := (30840*(G*r)+15*z,45279*(G*r))
def slab (G : Nat) : Point := (15990*G,23483*G)
def entry (G r z : Nat) := Flow.Paths.join (stamp G r z) (slab G)

theorem localStamp (G r z : Nat) : localStep (stamp G r z) := by
  dsimp [localStep,stamp];omega

theorem sum (G r z a b : Nat) :
    Flow.Paths.join (stamp G r z) (stamp G a b)=stamp G (r+a) (z+b) := by
  dsimp only [stamp,Flow.Paths.join]
  rw [Nat.mul_add G]
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem enterSum (G r z a b : Nat) :
    Flow.Paths.join (entry G r z) (stamp G a b)=entry G (r+a) (z+b) := by
  dsimp only [entry]
  rw [←sum]
  dsimp only [Flow.Paths.join]
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem same (h : 0<G) {r z a b : Nat} :
    stamp G r z=stamp G a b ↔ r=a ∧ z=b := by
  constructor
  · intro e
    have y := congrArg Prod.snd e
    have x := congrArg Prod.fst e
    dsimp only [stamp] at x y
    have u : G*r=G*a := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left h u,by omega⟩
  rintro ⟨rfl,rfl⟩;rfl

theorem sameEntry (h : 0<G) {r z a b : Nat} :
    entry G r z=entry G a b ↔ r=a ∧ z=b := by
  rw [←same h]
  simp [entry,Flow.Paths.join,Prod.mk.injEq,Prod.ext_iff]

def gate (G D k : Nat) := stamp G k (2*(G*k)+k/D)
def arm (G D k n : Nat) := entry G (k+2*D*n)
  (2*(G*k)+k/D+2+(G*(2*D)-1)*n)
def marker (G D m : Nat) := entry G (m+2*D*(m/D)) (G*m+G*(m+2*D*(m/D))+2)
def hop (G : Nat) : Point := (15990*G+30,23483*G)

theorem startArm (G D k : Nat) : Flow.Paths.join (gate G D k) (hop G)=arm G D k 0 := by
  apply Prod.ext <;> simp only [gate,stamp,hop,arm,entry,slab,Flow.Paths.join,Nat.mul_zero,Nat.add_zero] <;> omega

theorem stepArm (G D k n : Nat) :
    arm G D k (n+1)=Flow.Paths.join (arm G D k n) (stamp G (2*D) (G*(2*D)-1)) := by
  rw [arm,arm,enterSum,Nat.mul_succ,Nat.mul_succ]
  simp only [Nat.add_assoc]

theorem grow (d : 0<D) {a b : Nat} (e : a≤b) : a/D≤b/D :=
  (Nat.le_div_iff_mul_le d).mpr
    (Nat.le_trans ((Nat.le_div_iff_mul_le d).mp (Nat.le_refl _)) e)

theorem contact (h : 0<G) (d : 0<D) :
    arm G D k n=marker G D m ↔ m=k ∧ n=k/D := by
  have u : 0<G*(2*D) := Nat.mul_pos h (by omega)
  have z : (G*(2*D)-1)*n+n=G*(2*D*n) := by
    rw [←Nat.succ_mul,show (G*(2*D)-1).succ=G*(2*D) by omega,Nat.mul_assoc]
  rw [arm,marker,sameEntry h]
  constructor
  · rintro ⟨r,t⟩
    have e := congrArg (G*·) r
    dsimp only at e
    rw [Nat.mul_add G k] at e
    have eq : G*k+k/D=G*m+n := by omega
    rcases Nat.lt_trichotomy k m with a|a|a
    · have f := Nat.mul_lt_mul_of_pos_left a h
      have g := grow d (Nat.le_of_lt a)
      have v : n≤m/D := by omega
      have w := Nat.mul_le_mul_left (2*D) v
      omega
    · subst m;exact ⟨rfl,by omega⟩
    have f := Nat.mul_lt_mul_of_pos_left a h
    have g := grow d (Nat.le_of_lt a)
    have v : m/D≤n := by omega
    have w := Nat.mul_le_mul_left (2*D) v
    omega
  rintro ⟨rfl,rfl⟩
  rw [Nat.mul_add G]
  exact ⟨rfl,by omega⟩

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
