import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualPacket

/-!
A single boundary with its high side to the west, even one chosen
after seeing the entire orbit, cannot reproduce the necessary pair of
raw samples for a positive payment. Only the eastward speed is bounded.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap)

variable {M : Machine} {G i : Nat} {x : Row}

/-- A boundary may depend on the program, the input and the entire
history. Its only speed restriction is at most one cell east per tick. -/
def Wall (endAt : Nat → Int) := ∀t u : Nat,t≤u → endAt u+↑t≤endAt t+↑u

def bit (endAt : Nat → Int) (p : Point) :=
  decide ((↑p.1 : Int)+408-↑p.2≤endAt p.1)

theorem impossible (x : Row) {p q : Point} (a : tap x p=false) (b : tap x q=true)
    (t : q.1=p.1+5) (r : q.2+1=p.2) (e : Nat → Int) (w : Wall e) :
    ¬(bit e p=tap x p ∧ bit e q=tap x q) := by
  rw [a,b,bit,bit,decide_eq_false_iff_not,decide_eq_true_eq]
  have y := w p.1 q.1 (by omega)
  omega

/-- The two samples must both be correct. A moving boundary
cannot produce the pair whenever a positive addition is selected. -/
theorem noWall (h : Room M G) (f : Live x M G i) (v : 0<(line M i).b)
    (e : Nat → Int) (w : Wall e) :
    let a := (line M i).a
    let r := i%M.d
    let n := count M i
    let p := probe G M.d a r i n
    let q := flag G M.d a r i n
    ¬(bit e p=tap x p ∧ bit e q=tap x q) := by
  have k := raw h f
  have b := k.2
  rw [sign,bne_iff_ne.mpr (by omega)] at b
  have a := k.1 (count M i) (Nat.le_refl _)
  rw [bne_eq_false_iff_eq.mpr rfl] at a
  exact impossible x a b (neighbors ..).1 (neighbors ..).2 e w

theorem reversed (h : Room M G) (f : Live x M G i)
    (e : Nat → Int) (w : Wall e) :
    let a := (line M i).a
    let r := i%M.d
    let p := probe G M.d a r i 0
    let q := probe G M.d a r i (count M i)
    ¬((!bit e p)=tap x p ∧ (!bit e q)=tap x q) := by
  intro a r p q
  have l : 0<count M i := by
    rw [count,evaluate,mark]
    split <;> omega
  have u := (raw h f).1
  have t := u 0 (Nat.zero_le _)
  rw [bne_iff_ne.mpr (by omega)] at t
  have b := u (count M i) (Nat.le_refl _)
  rw [bne_eq_false_iff_eq.mpr rfl] at b
  have m : p.1≤q.1 ∧ p.2=q.2 := by
    dsimp only [p,q,probe,output,Flow.Paths.join,Tag.Return.Needle.entry,Tag.Return.Needle.stamp]
    rw [Nat.mul_zero];omega
  have y := w p.1 q.1 m.1
  change tap x p=true at t
  change tap x q=false at b
  rw [t,b,bit,bit,Bool.not_eq_true',Bool.not_eq_false',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
