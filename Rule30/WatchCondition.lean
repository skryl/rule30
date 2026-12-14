import Rule30.WatchCompare

/-!
Every odd payload joins the two alternating classes after two
crossings. A gate on two actual cells of the first result determines
the phase. Once in these classes, changing the carried cell alone
reverses the bit at the next crossing.
-/
namespace Rule30.Watched.Control.Twelve

open Store

def select (x : Nat) := x.testBit 6 || x.testBit 7

private def small : List Nat := [87,319,831,855,1111,1215,1343,1879]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem first : Banks.check 16 (fun i => small.contains (i%2048)) (plan (commands 10))
    [6088,14280,22472,30664,38856,47048,55240,63432]=true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8000 in
private theorem second : ∀ i∈small,
    Banks.check 23 (fun z => z%8192==pattern (select i)) (plan (commands 10))
      [block i]=true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem changed : ∀ q : Bool,
    Banks.check 25 (fun z => z%8192==pattern q) (plan (commands 10))
      [block (pattern q ^^^ 8)]=true := by decide +kernel

variable {x : Nat} {q : Bool}

theorem settles (h : x.testBit 0=true) : Tag (move (move x)) (select (move x)) := by
  have f : block x%2^16∈[6088,14280,22472,30664,38856,47048,55240,63432] := by
    have r : x%2=1 := by simpa using h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold block
    omega
  have g := (certified _ (by decide) f first).2
  have l : move x%2^16%2048∈small := by simpa using g
  rw [show move x%2^16%2048=move x%2^11 by omega] at l
  have j : block (move x)%2^23∈[block (move x%2^11)] := by
    simp only [List.mem_singleton,block]
    omega
  have e : move (move x)%2^23%8192=pattern (select (move x%2^11)) :=
    beq_iff_eq.mp (certified _ (by decide) j (second _ l)).2
  have t : select (move x%2^11)=select (move x) := by
    rw [select,select,←initial (move x) 11 6 (by decide),←initial (move x) 11 7 (by decide)]
  rw [t] at e
  unfold Tag
  omega

theorem Tag.flip (h : Tag x q) : Tag (move (x ^^^ 8)) q := by
  have a : Match (x ^^^ 8) (pattern q ^^^ 8) 13 := by
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=13) h i hi]
  have b : (x ^^^ 8)%2^13=pattern q ^^^ 8 := by
    rw [a.clip]
    cases q <;> decide
  have f : block (x ^^^ 8)%2^25∈[block (pattern q ^^^ 8)] := by
    rw [List.mem_singleton,←b]
    unfold block
    omega
  have u : move (x ^^^ 8)%2^25%8192=pattern q :=
    beq_iff_eq.mp (certified _ (by decide) f (changed q)).2
  unfold Tag
  omega

end Rule30.Watched.Control.Twelve
