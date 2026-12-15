import Rule30.WatchHeadSirenScale

/-! The issued cell lies far to the right of the fixed receiver. The launch offset matters here. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
open Mount (time)

variable {p : Program} {w : Word} (m : Mount p w)

theorem leftmost (j : Nat) :
    m.deck.q.tap m.k-↑(m.deck.B j)≤m.deck.tap j := by
  apply Int.le_of_not_gt
  intro h
  exact m.deck.L j ((m.deck.change j).2 _ h)

theorem limitExtra (t : Nat) : extra t≤5 := by
  unfold extra
  split <;> omega

theorem ray (atZero : m.d+m.b=0) (onRight : m.b≤(panel p).tap m.k) (j : Nat) :
    -(2*↑((panel p).P*2^j:Nat)+160)≤m.d+m.deck.tap j := by
  let r := (panel p).tap m.k
  let t := (panel p).P*2^j
  have g : reach m.b r t≤t+160 := by
    have a := limitExtra (t%310)
    have b : (m.b-r).toNat=0 := by unfold r;omega
    rw [reach,b];omega
  have a := leftmost m j
  change r-↑(witness m.b r t)≤m.deck.tap j at a
  rw [(witnessAt ..).2] at a
  change -(2*↑t+160)≤m.d+m.deck.tap j
  omega

def Fixed := m.d+m.b=0 ∧ m.b≤(panel p).tap m.k

theorem fixed (p : Program) (w : Word) (k : Nat) (u : Word) :
    Fixed (setup p w k u) := by
  dsimp only [Fixed,setup,top]
  omega

theorem far {p : Target} {w : Word} {m : Board p w} (g : Fixed m)
    {i k t : Nat} (a : Issued m i k t) (b : m.sensor k t=false) :
    2463*↑(time (p:=(target p).prog) t)≤2495*(m.site k t+160) := by
  have e := ray m g.1 g.2 k
  have h := Nat.mul_le_mul_left (panel (target p).prog).P (lowAge m a b).2
  rw [Nat.mul_left_comm _ 2495 _,Nat.mul_left_comm _ 16 _] at h
  rw [Mount.site,time]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
