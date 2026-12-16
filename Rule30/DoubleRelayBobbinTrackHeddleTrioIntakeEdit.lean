import Rule30.DoubleRelayBobbinTrackHeddleTrioIntake

/-! One real input site changes the readback time of every singleton produced by the stationary program. The same test works at the upstream Bridge site 4,387 ticks earlier. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Intake
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Feed.Memory (plug)
open Post

theorem difference {y : Row} (p : Carries x b) (q : Carries y (!b)) (k : Nat) :
    (bitAt x k ≠ bitAt y k ↔ k%3≠1) ∧
    (state b k).tape ≠ (state (!b) k).tape := by
  rw [p.raw,q.raw]
  obtain ⟨n,rfl|rfl|rfl⟩ := split k
  · rw [(front b n).1,(front (!b) n).1,cycle,cycle]
    cases b <;> simp [gate,CTS.initial,show (3*n)%3=0 by omega]
  · rw [(front b n).2.1,(front (!b) n).2.1,middle,middle]
    cases b <;> simp [mid,show (3*n+1)%3=1 by omega]
  rw [(front b n).2.2,(front (!b) n).2.2,endStep,endStep]
  cases b <;> simp [last,show (3*n+2)%3=2 by omega]

/-- The singleton emitted by the second command is read after its previous
tail (zero or two symbols), at a head cell 3 or 11 ticks later. -/
theorem singleton (p : Carries x b) (n : Nat) :
    let j := 3*n+1
    let q := (state b j).tape.tail
    let k := j+1+q.length
    (state b (j+1)).tape=q ++ [true] ∧ written b j=[true] ∧
    bitAt x k=true ∧ tick k=tick j+(if b then 11 else 3) ∧
    site k=(if b then 0 else 3) := by
  intro j q k
  have w := (writes b n).2.1
  have v : q=(if b then [false,true] else []) := by
    unfold q j;rw [middle];cases b <;> rfl
  refine ⟨?_,w,?_⟩
  · unfold j
    rw [show 3*n+1+1=3*n+2 by omega,endStep,v]
    cases b <;> rfl
  rw [p.raw]
  unfold k
  rw [v]
  unfold j
  cases b
  · change head false (3*n+2)=true ∧ tick (3*n+2)=tick (3*n+1)+3 ∧ site (3*n+2)=3
    rw [(front false n).2.2]
    simp [tick,site,show (3*n+2)%3=2 by omega] <;> omega
  change head true (3*n+4)=true ∧ tick (3*n+4)=tick (3*n+1)+11 ∧ site (3*n+4)=0
  rw [show 3*n+4=3*(n+1)+1 by omega,(front true (n+1)).2.1]
  simp [tick,site,show (3*(n+1)+1)%3=1 by omega] <;> omega

theorem changeAt (r : Ready x) (g : Packet.Has x 2 plug.1 plug.2) :
    let y := flip x 34
    Carries (run x 77) (x 34) ∧ Carries (run y 77) (!x 34) := by
  intro y
  have s : Ready y := r.replace fun i h => if_neg (by omega)
  have f : Packet.Has y 2 32 plug.2 := by
    intro k l
    exact (g k l).trans (if_neg (by omega : (2:Int)+↑k≠34)).symm
  have v : y 34=(!x 34) := if_pos rfl
  exact ⟨carries (Switch.stores r g),v ▸ carries (Switch.stores s f)⟩

open Feed.Bridge (board receive during)
theorem linked (b e : Bool) :
    Carries (run (Feed.Bridge.receive plug b e) 77) (b ^^ e) := by
  have s := Switch.stores (Feed.Bridge.armed plug b e) (Feed.Bridge.pre plug b e)
  have v : Feed.Bridge.receive plug b e 34=(b ^^ e) := Feed.Bridge.output plug b e
  rw [v] at s
  exact carries s

theorem upstream (b : Bool) :
    let y := run (Feed.Bridge.board plug b) 2776
    y 4421=b ∧ Carries (run y 4464) b ∧ Carries (run (flip y 4421) 4464) (!b) := by
  intro y
  have a := linked b false
  have d := linked b true
  simp only [Feed.Bridge.receive,during,Bool.false_eq_true,if_false,if_true,
    Bool.xor_false,Bool.xor_true,←run_add] at a d
  refine ⟨Feed.Bridge.generated plug b,?_,d⟩
  unfold y
  rw [←run_add]
  exact a

end Intake

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
