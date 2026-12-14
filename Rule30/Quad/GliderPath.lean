import Rule30.Quad.GliderHops

/-! Crossing certificates. The first part reaches a cut at tick 199
with ten command bits and all the target bits still determined. The
second part restores the pulse independently of the outgoing data.
The computation below uses only kernel checks of local continuations. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

private def known : Bool → Bool → Nat
  | false, false => 278
  | false, true => 258
  | true, false => 278
  | true, true => 252

def reached : Bool → Bool → Nat
  | false, false => 0x3b46d568a9abe8d146f597f675ac2769af95ddcc31a39e0deae45216d0a8a6b6124ad2
  | false, true => 0x2bed332da9da752888f9cd59f78c20154a5626c06e9f7cc2891ae6af3e34d8fea
  | true, false => 0x1346d568a9abe8d146f597f675ac2769af95ddcc31a39e0deae45216d0a8a6b6124ad2
  | true, true => 0x4d332da9da752888f9cd59f78c20154a5626c06e9f7cc2891ae6af3e34d8fea

private def advance : Bool → Bool → Hops
  | false, false => [(3,2),(4,2),(6,3),(3,3),(5,2),(3,3),(5,3),(4,3),(3,3),(3,3),(5,3),(4,3),
     (3,2),(5,3),(3,3),(4,4),(4,3),(4,3),(4,3),(4,2),(3,3),(6,4),(3,2),(4,2),
     (4,4),(4,3),(5,3),(5,3),(9,3),(3,3),(6,5),(3,3),(4,3),(4,3),(4,3),(4,3),
     (3,3),(9,2),(4,3),(9,2),(4,3),(7,2),(4,3),(5,3),(4,3)]
  | false, true => [(3,2),(4,2),(6,3),(3,3),(5,2),(3,3),(5,3),(4,3),(3,3),(3,3),(5,3),(4,3),
     (5,4),(4,2),(8,9),(4,3),(3,3),(4,2),(5,3),(3,3),(5,3),(3,3),(4,3),(3,3),
     (3,3),(4,3),(4,3),(3,3),(4,3),(7,2),(3,3),(3,3),(3,3),(5,2),(7,3),(6,3),
     (3,3),(3,3),(9,2),(5,3),(4,3),(3,3),(8,2),(3,3),(5,3),(5,3)]
  | true, false => [(3,2),(4,2),(6,3),(3,3),(6,3),(4,3),(4,3),(5,3),(3,3),(3,3),(3,3),(7,2),
     (3,3),(6,2),(4,3),(4,3),(5,3),(3,3),(5,3),(3,3),(5,3),(4,3),(5,3),(5,3),
     (5,3),(4,3),(3,3),(3,3),(9,2),(4,3),(3,3),(4,3),(3,3),(4,3),(3,3),(7,2),
     (4,3),(4,2),(3,3),(7,2),(4,3),(6,3),(4,3),(4,3),(4,4),(4,2)]
  | true, true => [(3,2),(4,2),(6,3),(3,3),(6,3),(4,3),(4,3),(5,3),(3,3),(3,3),(3,3),(7,2),
     (3,3),(6,2),(4,3),(4,3),(5,3),(3,3),(5,3),(3,3),(5,3),(4,3),(5,3),(5,3),
     (5,3),(4,3),(3,3),(3,3),(9,2),(4,3),(3,3),(4,3),(3,3),(4,3),(3,3),(7,2),
     (4,3),(4,2),(3,3),(7,2),(4,3),(6,3),(4,3),(4,3),(4,4),(4,2)]

private def finish : Bool → Bool → Hops
  | false, false => [(9,2),(5,3),(4,3),(3,3),(6,3),(5,3),(3,3),(2,2),(4,3),(4,3),(3,3),(9,2),
     (4,3),(4,3),(3,3),(7,2),(4,3),(4,4),(3,2),(4,4),(4,4),(4,3),(6,5),(5,2),
     (3,3),(4,3),(5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),
     (5,3),(6,5),(5,3),(5,3),(7,2),(2,2)]
  | false, true => [(3,3),(5,2),(3,3),(5,3),(3,3),(3,3),(7,2),(4,3),(4,3),(5,3),(3,3),(4,3),
     (4,3),(4,3),(3,3),(9,2),(5,2),(3,3),(4,3),(5,3),(3,3),(5,2),(3,3),(4,3),
     (5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),(5,3),(6,5),
     (5,3),(5,3),(7,2),(2,2)]
  | true, false => [(4,2),(4,3),(6,3),(5,3),(3,3),(3,3),(9,2),(3,3),(4,3),(4,3),(3,3),(9,2),
     (4,3),(4,3),(3,3),(7,2),(4,3),(4,4),(3,2),(4,4),(4,4),(4,3),(6,5),(5,2),
     (3,3),(4,3),(5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),
     (5,3),(6,5),(5,3),(5,3),(7,2),(2,2)]
  | true, true => [(2,2),(8,5),(5,2),(3,3),(3,2),(3,3),(3,3),(5,2),(3,3),(6,2),(3,3),(4,2),
     (5,3),(3,3),(6,3),(4,4),(3,2),(4,4),(4,4),(3,2),(3,3),(6,5),(5,2),(3,3),
     (4,3),(5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),(5,3),
     (6,5),(5,3),(5,3),(7,2),(2,2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem pathChecked (p d : Bool) :
    ticks (advance p d)=199 ∧ 199+ticks (finish p d)=duration d ∧
    size d+10≤known p d ∧
    walk (known p d) (reached p d) (phase d) (span d+23)
      (join 1 (span d) (raw p d) token) (advance p d)=true ∧
    walk 23 token (phase d+199) (known p d) (reached p d) (finish p d)=true := by
  decide +revert +kernel

variable {q p d : Bool} {x : Row} {j : Int}

theorem pulse (h : Has x j (span d) (stage p d 0)) (k : Has x (j+span d) 23 token) :
    Clear x j (phase d) (duration d) ∧
    Has (frame x 199) j (size d+10) (reached p d) ∧
    Has (frame x (duration d)) j 23 token := by
  obtain ⟨time,done,sz,a,b⟩ := pathChecked p d
  obtain ⟨head,cut⟩ := walked ((initial h).append k) a
  rw [time] at head cut
  obtain ⟨tail,out⟩ := walked cut b
  rw [←add,done] at out
  have clear := head.append tail
  rw [done] at clear
  exact ⟨clear,fun i hi => cut i (Nat.lt_of_lt_of_le hi sz),out⟩

def snapshot (q p d : Bool) := if q then reached p d else stage p d 199

theorem cross (h : Has x j (span d) (stage p d 0)) (k : Port x (j+span d) q) :
    Clear x j (phase d) (duration d) ∧
    Has (frame x 199) j (size d+10) (snapshot q p d) ∧
    Port (frame x (duration d)) j q := by
  cases q with
  | true => exact pulse h k
  | false =>
    have a : Feed x j (phase d) := by
      intro s
      exact edge (still h k s)
    refine ⟨fun s _ => a s,fun i hi => still h k 199 i (by unfold span;omega),?_⟩
    intro s
    rw [←add,sync_eq (u:=phase d+(duration d+s)) (by have := elapsed d;omega)]
    exact a _

end Rule30.Quad.Glider.Transfer
