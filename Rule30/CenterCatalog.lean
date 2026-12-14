import Rule30.CenterCycle

/-!
Kernel-checked exclusions for particular primitive words. The tests
apply after any finite transient. A doubled input block permits a
response that takes two periods to repeat.
-/

namespace Rule30.Center.Cycle

def digits (s : String) := s.toList.map (· == '1')

structure Entry where
  pattern : String
  depth : Nat
  twice : Bool
  levels : List (Nat × Nat)

def Entry.block (e : Entry) :=
  let v := digits e.pattern
  if e.twice then v ++ v else v

def Entry.good (e : Entry) :=
  (0 < e.block.length) && (0 < e.depth) &&
    (collect e.depth e.block 0 e.levels == Masks.full e.depth)

theorem Cycles.twice {x : Row} {i : Int} {w : List Bool}
    (h : Cycles x i w) : Cycles x i (w ++ w) := by
  constructor
  · intro j hj
    by_cases early : j < w.length
    · rw [List.getElem_append_left early,h.1 j early]
    · rw [List.getElem_append_right (by omega)]
      have short : j-w.length < w.length := by rw [List.length_append] at hj; omega
      have eq := h.2 (j-w.length) (by omega)
      rw [Nat.sub_add_cancel (by omega : w.length ≤ j)] at eq
      rw [eq,h.1 _ short]
  · intro j _
    rw [List.length_append,← Nat.add_assoc,h.2 _ (by omega),h.2 _ (by omega)]

theorem Entry.excludes {x : Row} {i b : Int} (e : Entry) (ok : e.good = true)
    (edge : Edge x b) (seen : Cycles x i (digits e.pattern)) : False := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  apply Cycle.excludes (rs:=e.levels) (i:=i) ok.1.1 ok.1.2 ok.2 edge
  unfold block
  split
  · exact seen.twice
  exact seen

/- Each entry gives the input, right depth, doubling flag, and pairs
of predicted responses and iteration counts. Every iteration count
is a search hint. The final inclusion is checked independently. -/

def rows8 : List Entry := [
  ⟨"10000000", 12, false, [(248,5),(248,1),(254,2),(192,2),(240,1),(252,2),(0,1),(254,0)]⟩,
  ⟨"11000000", 6, false, [(252,2),(248,1),(252,0)]⟩,
  ⟨"11111110", 5, false, [(0,1),(128,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows8_ok : rows8.all Entry.good = true := by
  decide +kernel

def rows10 : List Entry := [
  ⟨"1000000000", 12, true, [(1041400,2),(1041404,2),(984048,2),(1045496,1),(787440,0)]⟩,
  ⟨"1100000000", 6, false, [(1020,1),(1016,1),(1020,0)]⟩,
  ⟨"1111111100", 8, false, [(512,3),(512,1),(768,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows10_ok : rows10.all Entry.good = true := by
  decide +kernel

def rows11 : List Entry := [
  ⟨"10000000000", 6, false, [(2040,1),(2032,1),(1536,0)]⟩,
  ⟨"11000000000", 6, false, [(2044,1),(2044,1),(2044,0)]⟩,
  ⟨"11000000010", 6, false, [(504,1),(448,1),(480,1),(1532,0)]⟩,
  ⟨"11110000000", 6, false, [(2032,1),(2016,1),(0,0)]⟩,
  ⟨"11111111010", 5, false, [(0,1),(1280,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows11_ok : rows11.all Entry.good = true := by
  decide +kernel

def rows12 : List Entry := [
  ⟨"100000000000", 6, false, [(4088,1),(4094,1),(3072,0)]⟩,
  ⟨"101000000000", 7, false, [(4080,1),(4032,1),(3584,1),(0,0)]⟩,
  ⟨"110000000000", 6, false, [(4092,1),(4064,1),(4092,0)]⟩,
  ⟨"111000000010", 8, false, [(1008,1),(896,1),(512,1),(3064,0)]⟩,
  ⟨"111100000000", 6, false, [(4080,1),(4064,1),(0,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows12_ok : rows12.all Entry.good = true := by
  decide +kernel

def rows13 : List Entry := [
  ⟨"1000000000000", 6, false, [(8184,1),(8190,1),(6144,0)]⟩,
  ⟨"1010000000000", 7, false, [(8176,1),(8128,1),(0,0)]⟩,
  ⟨"1100000000000", 6, false, [(8188,1),(8188,1),(8188,0)]⟩,
  ⟨"1100000000010", 6, false, [(2040,1),(6140,1),(6140,0)]⟩,
  ⟨"1100000000100", 6, false, [(1020,1),(5112,1),(7164,0)]⟩,
  ⟨"1100000001010", 11, false, [(508,2),(508,2),(508,2),(448,1),(5628,0)]⟩,
  ⟨"1101000000000", 7, false, [(8164,1),(8068,1),(8128,1),(0,0)]⟩,
  ⟨"1110100000000", 9, false, [(8160,1),(8064,1),(6144,1),(0,0)]⟩,
  ⟨"1111000000000", 6, false, [(8176,1),(8176,1),(0,0)]⟩,
  ⟨"1111000000010", 6, false, [(2016,1),(1792,1),(6128,0)]⟩,
  ⟨"1111100000000", 8, false, [(8128,4),(8064,1),(8128,1),(0,0)]⟩,
  ⟨"1111111000010", 6, false, [(1792,1),(0,1),(4096,0)]⟩,
  ⟨"1111111100010", 5, false, [(1536,1),(5888,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows13_ok : rows13.all Entry.good = true := by
  decide +kernel

def rows14 : List Entry := [
  ⟨"10000000000000", 6, false, [(16376,1),(16382,1),(12288,0)]⟩,
  ⟨"10001000000000", 9, true, [(266485640,1),(266485260,1),(260259720,1),(229390,1),(268156910,0)]⟩,
  ⟨"10100000000000", 7, false, [(16368,1),(16378,1),(0,0)]⟩,
  ⟨"11000000000000", 6, false, [(16380,1),(16380,1),(16380,0)]⟩,
  ⟨"11000000000010", 6, false, [(4088,1),(4064,1),(12284,0)]⟩,
  ⟨"11000000000100", 6, false, [(2044,1),(2016,1),(14332,0)]⟩,
  ⟨"11000000001010", 8, false, [(1020,1),(992,1),(1016,1),(11260,0)]⟩,
  ⟨"11001100000000", 6, false, [(16332,1),(16264,1),(16332,0)]⟩,
  ⟨"11010000000000", 6, false, [(16356,1),(16256,1),(16372,1),(0,0)]⟩,
  ⟨"11011000000000", 6, false, [(16324,1),(16128,0)]⟩,
  ⟨"11011000000010", 7, false, [(4064,2),(4068,1),(4036,1),(3840,0)]⟩,
  ⟨"11100000000010", 8, false, [(4080,1),(12280,1),(12280,0)]⟩,
  ⟨"11101000000000", 9, false, [(16352,1),(16128,1),(14336,1),(16360,0)]⟩,
  ⟨"11110000000000", 6, false, [(16368,1),(16368,1),(0,0)]⟩,
  ⟨"11111000000000", 8, false, [(16320,3),(16320,1),(0,0)]⟩,
  ⟨"11111000000010", 9, false, [(4032,1),(0,2),(0,1),(3584,0)]⟩,
  ⟨"11111111000010", 6, false, [(3584,1),(12032,0)]⟩,
  ⟨"11111111001010", 5, false, [(512,1),(11008,0)]⟩,
  ⟨"11111111100010", 5, false, [(3072,0)]⟩,
  ⟨"11111111101100", 5, false, [(12288,0)]⟩,
  ⟨"11111111101110", 5, false, [(0,0)]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem rows14_ok : rows14.all Entry.good = true := by
  decide +kernel

def entries := rows8 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14)))))

theorem checked : ∀ e ∈ entries, e.good = true := by
  intro e h
  simp only [entries,List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact (List.all_eq_true.mp rows8_ok e) h
  · exact (List.all_eq_true.mp rows10_ok e) h
  · exact (List.all_eq_true.mp rows11_ok e) h
  · exact (List.all_eq_true.mp rows12_ok e) h
  · exact (List.all_eq_true.mp rows13_ok e) h
  · exact (List.all_eq_true.mp rows14_ok e) h

def prohibited := entries.map Entry.pattern

theorem excludes_listed {x : Row} {i b : Int} {w : String} (s : Nat)
    (edge : Edge x b) (listed : w ∈ prohibited) :
    ¬ Cycles (run x s) i (digits w) := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp listed
  exact e.excludes (checked e mem) (edge.after s)

end Rule30.Center.Cycle

namespace Rule30.Center
open Cycle

/-- A finite list of excluded eventual tails, valid at arbitrary onset. -/
theorem center_catalog {w : String} (s : Nat) (listed : w ∈ prohibited) :
    ¬ Cycles (run Counter.one s) 0 (digits w) :=
  excludes_listed s single listed

end Rule30.Center
