import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasGraph

/-! All candidate commands, including those outside the requested run, lie at equally spaced points on a single straight track. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

def gate (G d i k : Nat) :=
  let r := (d+1)*k+i
  beat G r (scale G*r+d*i)

theorem same (G d i k : Nat) (l : 0<G) :
    Flow.Paths.join (point G d k) (Junction.mark G (Junction.pace G d) (i+k))=
      gate G d i k := by
  have h : 0<scale G := by unfold scale;omega
  have := Nat.le_mul_of_pos_left (d*k) h
  dsimp only [point,beam,Junction.mark,Junction.pace,gate]
  rw [Balanced.sum]
  have a : d*k+(i+k)=(d+1)*k+i := by rw [Nat.succ_mul];omega
  rw [←a,Nat.sub_mul,Nat.one_mul,Nat.add_mul,Nat.mul_add d,Nat.mul_add (scale G) (d*k)]
  congr 1
  omega

theorem stride (G d i k : Nat) :
    gate G d i (k+1)=Flow.Paths.join (gate G d i k) (beat G (d+1) (scale G*(d+1))) := by
  dsimp only [gate]
  rw [Balanced.sum, Nat.mul_succ,show (d+1)*k+(d+1)+i=(d+1)*k+i+(d+1) by omega,
    Nat.mul_add (scale G) ((d+1)*k+i)]
  congr 1
  omega

theorem center (h : Room M G) (i k : Nat) :
    tap (rowAt M G i) (gate G M.d i k)=false := by
  have a := Junction.scanning h (all h i k).2 (Nat.le_refl _)
  rw [Balanced.absolute,same _ _ _ _ (Balanced.positive h),bne_self_eq_false] at a
  exact a

theorem sample (h : Room M G) (i k : Nat) {a : Option Nat} (b : bounded G a) :
    tap (rowAt M G i) (Flow.Paths.join (gate G M.d i k) (Balanced.wire G a))=false ↔
      a=linePort M (i+k) := by
  have p := Junction.instruction h (Junction.resumes (all h i k).2) b
  rw [Junction.command,Balanced.absolute] at p
  rw [←same _ _ _ _ (Balanced.positive h)]
  have assoc (r s t : Point) :
      Flow.Paths.join (Flow.Paths.join r s) t=Flow.Paths.join r (Flow.Paths.join s t) := by
    simp only [Flow.Paths.join,Nat.add_assoc]
  rw [assoc]
  exact p

def lit (x : Row) (G d i k : Nat) :=
  tap x (Flow.Paths.join (gate G d i k) (Balanced.wire G none))=false

theorem lane (h : Room M G) (i k : Nat) :
    lit (rowAt M G i) G M.d i k ↔ M.done (i+k) := by
  rw [lit,sample h i k (show bounded G none from Balanced.positive h),
    eq_comm (a:=none),Balanced.optionData]

theorem shift (M : Machine) (i k : Nat) : M.lookup (i+M.d*k)=M.lookup i := by
  unfold Machine.lookup
  congr 1
  apply Fin.ext
  exact Nat.add_mul_mod_self_left _ _ _

theorem periodic (h : Room M G) (i k n : Nat) :
    lit (rowAt M G i) G M.d i (k+M.d*n) ↔ lit (rowAt M G i) G M.d i k := by
  rw [lane h,lane h,←Nat.add_assoc,Machine.done,shift]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
