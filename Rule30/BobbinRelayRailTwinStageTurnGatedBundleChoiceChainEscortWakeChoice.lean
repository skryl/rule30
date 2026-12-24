import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEcho

/-!
Two clock candidates in the same table row have identical command fields. Their eastern packets still differ.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G i n j L a z w : Nat}

def candidate (x : Row) (G d i n : Nat) :=
  Flow.Relay.move x (guide G d i (d*n))

def trace (x : Row) (G d i n L : Nat) :=
  packet (Flow.Relay.move (candidate x G d i n) (listen G d n)) L

theorem offered (h : Room M G) (v : 2≤G) (f : repeatable x M G i) (n : Nat) :
    repeatable (candidate x G M.d i n) M G n :=
  (candidates h v f n).2

theorem same (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i)
    (n j : Nat) :
    let y := candidate x G M.d i n
    let k := n+M.d*j
    let u := candidate x G M.d i k
    (Halt y G M.d ↔ Halt u G M.d) ∧
    ∀a z w,Spine.scans y G M.d n a z w ↔ Spine.scans u G M.d k a z w := by
  have p := offered h v f n
  have q := offered h v f (n+M.d*j)
  dsimp only
  constructor
  · rw [haltPath,haltPath,stopped h v p,stopped h v q]
    simp only [Machine.done,Machine.lookup,Nat.add_mul_mod_self_left]
  intro a z w
  rw [Spine.sampled h g v p,Spine.sampled h g v q]
  simp only [Balanced.weight,payment,Machine.done,Machine.lookup,
    (Balanced.phase M n j).1,Nat.add_mul_mod_self_left]

theorem closeBy (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i)
    (e : Spine.scans (candidate x G M.d i n) G M.d n a z w) :
    lag M.d n=M.d-(z-1)/a ∧ Junction.link (Junction.slot G z w) (closing G M.d n) := by
  have l := (Spine.sampled h g v (offered h v f n)).mp e
  refine ⟨?_,Junction.toLaunch (together M.pos n).1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.1 _⟩
  rw [lag,l.2.2.2.1,Balanced.weight,←l.2.2.1,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ e.1]

theorem distinction (h : Room M G) (v : 2≤G) (f : repeatable x M G i) (n : Nat)
    (p : 0<j) (l : widthAt G M.d ((M.d+1)*j)≤L) :
    trace x G M.d i n L≠trace x G M.d i (n+M.d*j) L := by
  have atStep (k : Nat) : trace x G M.d i k L=packet (row x G M.d (M.d*i) (epoch M.d i k)) L := by
    rw [trace,candidate,Flow.Relay.joined,←echo,atAxis v M.pos]
    rfl
  rw [atStep,atStep,later M.pos]
  exact different (n:=(M.d+1)*j) h f
    (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) p)) (Nat.le_refl _) l

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
