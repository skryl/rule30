import Rule30.Quad.GliderTile

/-!
A four-site marker travels left by 523 rays in 390 ticks. The first
181 ticks give enough known sites to observe a conditional rewrite.
The second part regenerates the marker. The upper side is unrestricted.
-/
namespace Rule30.Quad.Glider
open Packet Plan.Packed Ruler

private def width : Bool → Nat
  | false => 286
  | true => 291

def middle : Bool → Nat
  | false => 0x237c8f55171fd1fc7a1222c9cab99ca9cc2a842e85d8db19c49d2055a55932a8bac35902
  | true => 0x4a37c80c7aa1738c66677bd57b5a7f24d518df3d25dceed00a620b3c743f50676ab455902

private def arrive : Bool → Hops
  | false =>
    [(5,3),(4,3),(5,2),(3,3),(5,2),(4,3),(4,3),(5,2),(3,3),(3,3),(4,2),(4,4),
     (4,2),(5,3),(3,3),(6,2),(3,3),(4,3),(3,3),(3,3),(6,3),(3,3),(3,3),(3,3),
     (6,2),(5,3),(3,3),(5,2),(3,2),(6,3),(4,3),(4,3),(6,3),(4,3),(3,3),(6,3),
     (5,3),(4,3),(5,3),(5,3),(5,3),(3,3),(4,3)]
  | true =>
    [(5,3),(4,3),(5,2),(3,3),(5,2),(4,3),(4,3),(5,2),(3,3),(3,3),(4,2),(4,4),
     (4,2),(5,3),(3,3),(6,3),(4,4),(3,2),(4,4),(4,4),(3,2),(3,3),(6,5),(5,2),
     (3,3),(4,3),(5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),
     (5,3),(6,5),(5,3),(5,3),(6,2),(3,2)]

private def depart : Bool → Hops
  | false =>
    [(4,3),(4,3),(4,3),(3,3),(6,2),(6,2),(4,3),(6,2),(6,3),(5,3),(4,3),(4,3),
     (5,3),(4,3),(3,3),(4,3),(6,3),(5,3),(3,3),(5,3),(5,3),(4,3),(3,3),(5,3),
     (6,2),(4,3),(4,3),(5,3),(4,3),(4,3),(5,3),(4,3),(5,3),(4,3),(4,3),(5,3),
     (6,3),(5,3),(6,2),(4,3),(3,3),(5,3),(4,3),(3,3),(4,3),(3,3),(4,3)]
  | true =>
    [(3,2),(4,2),(6,3),(3,3),(6,3),(4,3),(4,3),(5,3),(3,3),(4,3),(3,3),(6,2),
     (3,3),(6,2),(4,3),(4,3),(5,3),(3,3),(5,3),(3,3),(3,3),(6,2),(6,2),(3,3),
     (6,3),(4,3),(6,3),(4,3),(4,3),(4,3),(3,3),(4,3),(4,3),(4,3),(4,3),(3,3),
     (6,2),(5,3),(4,3),(6,2),(4,3),(6,3),(6,2),(6,3),(6,2),(4,3),(4,3)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked (b : Bool) :
    ticks (arrive b)=181 ∧ ticks (depart b)=209 ∧ 278≤width b ∧
    verify (width b) (middle b) 24 527 (join 1 523 (word b) 4) (arrive b)=true ∧
    verify 4 4 205 (width b) (middle b) (depart b)=true := by
  decide +revert +kernel

variable {j : Int} {x : Row} {b q : Bool}

theorem pass (h : Has x j 523 (tile b 0)) (r : Has x (j+523) 4 4) :
    Quiet x j 24 390 ∧ Has (frame x 181) j 278 (middle b) ∧ Has (frame x 390) j 4 4 := by
  obtain ⟨a,d,sz,f,g⟩ := checked b
  have head := (h.replace (Nat.le_refl _) (marks b).1).append r
  obtain ⟨front,mid⟩ := verified head f
  rw [a] at front mid
  obtain ⟨back,out⟩ := verified mid g
  rw [d] at back out
  rw [←add] at out
  exact ⟨front.append back,fun i hi => mid i (Nat.lt_of_lt_of_le hi sz),out⟩

def sample (q b : Bool) := if q then middle b else tile b 181

theorem cross (h : Has x j 523 (tile b 0)) (r : Entry x (j+523) q) :
    Quiet x j 24 390 ∧ Has (frame x 181) j 278 (sample q b) ∧
    Entry (frame x 390) j q := by
  cases q with
  | false =>
    have c := idle h r
    exact ⟨fun s _ => c s,fun i hi => continuation h r 181 i (by omega),
      c.delay.aligned (by decide)⟩
  | true => exact pass h r

end Rule30.Quad.Glider
