import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionRaw

/-!
One physical XOR of the two outputs makes a terminal strobe. The two
samples are one tick apart on the same light ray. A first low releases
zero. After a first high, the strobe distinguishes payment from waiting.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2200
set_option maxHeartbeats 900000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point tap localStep)

variable {M : Machine} {G i k : Nat} {x : Row}

/-- This cell has the two neighboring rails and the shared low rail
as its three actual Rule 30 parents. It is one tick after the far
output and advances east by one site. -/
def strike (p : Point) := Flow.Paths.join p (16,15)

theorem trigger (x : Row) (p : Point) :
    tap x (strike p)=Rule30.localRule (tap x (far p)) (tap x (near p)) (tap x (guardRay p)) := by
  let t := p.1+15
  let w := p.2+15
  change Rule30.run x (t+1) (↑(t+1 : Nat)+408-↑w)=
    Rule30.localRule (Rule30.run x t (↑t+408-↑w))
      (Rule30.run x t (↑t+408-↑(p.2+14 : Nat)))
      (Rule30.run x t (↑t+408-↑(p.2+13 : Nat)))
  have a : (↑(t+1 : Nat) : Int)+408-↑w-1=↑t+408-↑w := by omega
  have b : (↑(t+1 : Nat) : Int)+408-↑w=↑t+408-↑(p.2+14 : Nat) := by unfold w;omega
  have c : (↑(t+1 : Nat) : Int)+408-↑w+1=↑t+408-↑(p.2+13 : Nat) := by unfold w;omega
  rw [Rule30.run,Rule30.step,a,c,b]

def codeAt (x : Row) (p : Point) := (tap x (far p),tap x (strike p))

def terminal (b : Bool) := (b,true)
def more := (true,false)

theorem read (h : Room M G) (f : Live x M G i) (l : k≤count M i) :
    codeAt x (probe G M.d (line M i).a (i%M.d) i k)=
      if k=count M i then terminal (sign M i) else more := by
  obtain ⟨a,b,c⟩ := fired h f l
  rw [codeAt,trigger,a,b,c]
  by_cases e : k=count M i
  · rw [if_pos e,beq_iff_eq.mpr e]
    cases sign M i <;> rfl
  rw [if_neg e,beq_eq_false_iff_ne.mpr e]
  cases sign M i <;> rfl

def trainAt (x : Row) (G d a r k n : Nat) (s : Bool) :=
  (∀v<n,codeAt x (probe G d a r k v)=more) ∧
    codeAt x (probe G d a r k n)=terminal s

theorem readout (h : Room M G) (f : Live x M G i) {s : Bool} :
    trainAt x G M.d (line M i).a (i%M.d) i k s ↔ k=count M i ∧ s=sign M i := by
  constructor
  · rintro ⟨a,b⟩
    have c : k=count M i := by
      rcases Nat.lt_trichotomy k (count M i) with l|l|l
      · rw [read h f (Nat.le_of_lt l),if_neg (by omega)] at b
        exact False.elim (Bool.false_ne_true (congrArg Prod.snd b))
      · exact l
      have t := a _ l
      rw [read h f (Nat.le_refl _),if_pos rfl] at t
      exact False.elim (Bool.false_ne_true (congrArg Prod.snd t).symm)
    subst k
    rw [read h f (Nat.le_refl _),if_pos rfl] at b
    exact ⟨rfl,(congrArg Prod.fst b).symm⟩
  rintro ⟨rfl,rfl⟩
  constructor
  · intro v l
    rw [read h f (by omega),if_neg (by omega)]
  rw [read h f (Nat.le_refl _),if_pos rfl]

theorem successive (G d a r k n : Nat) :
    let p := probe G d a r k n
    strike p=Flow.Paths.join (far p) (1,0) ∧
    (0<d → far (probe G d a r k (n+1))=Flow.Paths.join (strike p) (15*d-1,0)) := by
  rw [(strides G d a r k n).1]
  dsimp only [strike,far,Flow.Paths.join]
  constructor
  · apply Prod.ext <;> dsimp <;> omega
  intro h
  apply Prod.ext <;> dsimp <;> omega

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
