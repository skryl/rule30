import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLaunch

/-!
The entire successor affects a physical release. The probe reacts
to its first opcode low and to the local collision pair. No running
index or residue is supplied to the finite controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (tap Point localStep)
open Charged.Dual.Collision (strike)

variable {M : Machine} {G i k j t m : Nat} {x : Row} {u : Point}

def delta (G d : Nat) := Flow.Paths.join (origin G d) (16+15*d,15)
def prize (G d a i n : Nat) :=
  Flow.Paths.join (beat G (pitch d*i) (slope G d a*i+d*n)) (delta G d)

def opening (x : Row) (G k : Nat) :=
  Charged.First (fun t => tap x (gate G t)) k

def command (x : Row) (G k j : Nat) :=
  j≤G ∧ Charged.First (fun t => tap x (code G k t)) j

def alarm (x : Row) (G : Nat) := ∃k,opening x G k ∧ tap x (code G k 1)=false

def relay (x : Row) (G d a k : Nat) (u : Point) :=
  ∃n s,trainAt x G d a k n s ∧
    u=Flow.Paths.join (strike (payAt G d a k n)) (Charged.Dual.pad d s)

def steer (x : Row) (G d k j t m : Nat) (u : Point) :=
  let a := Charged.action d j
  opening x G k ∧ command x G k j ∧
    chase G d a k t=marker G d a m ∧ relay x G d a m u

theorem found (h : Room M G) (f : Active x M G i) : opening x G k ↔ k=i :=
  Charged.earliest fun _ l => index h f l

theorem issued (h : Room M G) (f : Active x M G i) :
    command x G i j ↔ j=Charged.opcode M i+1 := by
  rw [command,Charged.earliest (i:=Charged.opcode M i+1) (fun _ l => instruction h f l)]
  have := (h.2 i).1
  omega

theorem stops (h : Room M G) (f : Active x M G i) : alarm x G ↔ M.done i := by
  simp only [alarm,found h f,exists_eq_left,instruction h f (j:=1) (by omega),
    bne_eq_false_iff_eq,eq_comm (a:=1), (Charged.order M i).2]

theorem adjusted (M : Machine) (G i : Nat) :
    let a := (Charged.line M i).a
    Flow.Paths.join (strike (payAt G M.d a i (Charged.Dual.count M i)))
      (Charged.Dual.pad M.d (Charged.Dual.sign M i)) =
    prize G M.d a i (M.next i) := by
  dsimp only
  rw [located]
  dsimp only [marker,lead,strike,Charged.Dual.pad,Charged.Dual.sign,Charged.Dual.count,
    Charged.Dual.mark,prize,delta,beat,Flow.Paths.join,Tag.Return.Needle.stamp]
  by_cases e : (Charged.line M i).b=0
  · rw [if_pos e,bne_eq_false_iff_eq.mpr e,Nat.mul_succ M.d (M.next i)]
    simp only [Nat.mul_zero,Bool.false_eq_true,if_false]
    apply Prod.ext <;> dsimp <;> omega
  rw [if_neg e,bne_iff_ne.mpr e,Nat.add_zero]
  apply Prod.ext <;> dsimp <;> omega

theorem released (h : Room M G) (f : Active x M G i) :
    relay x G M.d (Charged.line M i).a i u ↔ u=prize G M.d (Charged.line M i).a i (M.next i) := by
  rw [←adjusted]
  constructor
  · rintro ⟨n,s,t,e⟩
    obtain ⟨rfl,rfl⟩ := (readout h f).mp t
    exact e
  intro e
  exact ⟨_,_,(readout h f).mpr ⟨rfl,rfl⟩,e⟩

theorem steered (h : Room M G) (f : Active x M G i) :
    steer x G M.d k j t m u ↔
      k=i ∧ j=Charged.opcode M i+1 ∧ t=i ∧ m=i ∧
      u=prize G M.d (Charged.line M i).a i (M.next i) := by
  dsimp only [steer]
  rw [found h f]
  by_cases e : k=i
  · subst k
    rw [issued h f]
    by_cases c : j=Charged.opcode M i+1
    · subst j
      rw [(Charged.order M i).1,contact (positive h) M.pos (stride h i)]
      by_cases y : m=i
      · subst m
        rw [released h f]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [y,Ne.symm y]
    simp [c]
  simp [e]

theorem loadedRow (M : Machine) (G i : Nat) :
    Active (Flow.row (Flow.input i) (Flow.extent i) (Flow.bias i) 0 (bank M G)) M G i :=
  ⟨_,_,_,Flow.load _,rfl⟩

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
