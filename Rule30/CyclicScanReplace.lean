import Rule30.CyclicScanRange

/-! Rewrite the pending physical record with the alternative periodic
phase. The rest of the row, and hence the entire continuation, is
exact. A full-record change can flip the two eventual alarms even after
both local readouts. This is a different test from the single-cell edit. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def material (r : Pair) (t : Nat) := Balance.image (t%17) (path (record r))

def substitute (x : Row) (n i t : Nat) (r : Pair) : Row := fun j =>
  let a := east n i-14076+↑t
  if a≤j ∧ j<a+14076 then (material r t).testBit (j-a).toNat else x j

theorem recordImage (u v : Input) (r : Pair) (t : Nat)
    (l : t≤time (u++r::v).length u.length+516) :
    Strip (frame (board (u++r::v)) t)
      (position u (r::v)-14076) 14076 (material r t) := by
  have a := clearance (u++r::v).length u.length (by simp)
  have c := waiting u (r::v) t (by unfold entry;omega)
  have d := c.phase_eq (q:=t%17) (by omega)
  rw [stock,records,List.flatMap_cons,Balance.path_append,List.append_assoc] at d
  have f := Balance.strip d
  rw [Pace.length,(sizes r).1] at f
  intro i hi
  rw [upper _ _ _ (by
    unfold position port deadline east
    simp only [List.length_append,List.length_cons];omega)]
  exact f i hi

theorem below (u v : Input) (r s : Pair) (t : Nat)
    (l : t≤time (u++r::v).length u.length+516) :
    ∀ j<position u (r::v)-14076,
      frame (board (u++r::v)) t j=frame (board (u++s::v)) t j := by
  have m := clearance (u++r::v).length u.length (by simp)
  have g (p : Pair) : t<entry (u++[p]++v).length (u++[p]) := by
    unfold entry
    simp only [List.length_append,List.length_cons,List.length_nil] at *
    omega
  have h := belowSame (u++[r]) (u++[s]) v (by simp) t (g r) (g s)
  rw [show position (u++[r]) v=position u (r::v)-14076 by
    unfold position east
    simp only [List.length_append,List.length_cons,List.length_nil];omega] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem replace (u v : Input) (r s : Pair) (t : Nat)
    (l : t≤time (u++r::v).length u.length+516) :
    substitute (run (board (u++r::v)) t) (u++r::v).length u.length t s=
      run (board (u++s::v)) t := by
  have n : (u++r::v).length=(u++s::v).length := by simp
  let a := position u (r::v)-14076
  have g := recordImage u v s t (by rw [←n];exact l)
  rw [show position u (s::v)-14076=a by unfold a position;rw [n]] at g
  funext j
  change (if a+↑t≤j ∧ j<a+↑t+14076 then
    (material s t).testBit (j-(a+↑t)).toNat else run (board (u++r::v)) t j)=_
  split
  next e =>
    have p := g (j-(a+↑t)).toNat (by omega)
    rw [frame,show a+↑(j-(a+↑t)).toNat+↑t=j by omega] at p
    exact p.symm
  next e =>
    have p : frame (board (u++r::v)) t (j-↑t)=frame (board (u++s::v)) t (j-↑t) := by
      by_cases b : position u (r::v)≤j-↑t
      · exact upperSame u v r s t _ b
      exact below u v r s t l _ (by unfold a at *;omega)
    rw [frame,frame,Int.sub_add_cancel] at p
    exact p

theorem reset (u v : Input) (r s : Pair) (t : Nat)
    (l : t≤time (u++r::v).length u.length+516) :
    let y := substitute (run (board (u++r::v)) t) (u++r::v).length u.length t s
    (Balance.detector.eventually y ↔ high (u++s::v)=0) ∧
      ((∃ k, Column.seen y k) ↔ high (u++s::v)=0) := by
  have n : (u++r::v).length=(u++s::v).length := by simp
  have e : t≤report (u++s::v).length := by
    unfold report time at *
    simp only [List.length_append,List.length_cons] at *
    omega
  dsimp only
  rw [replace _ _ _ _ _ l]
  constructor
  · constructor
    · rintro ⟨k,h⟩
      rw [←run_add] at h
      exact (alarm _).mp ⟨_,h⟩
    intro z
    exact ⟨report (u++s::v).length-t,by rw [←run_add,Nat.add_sub_of_le e];exact positive z⟩
  have shift (k : Nat) :
      Column.seen (run (board (u++s::v)) t) k ↔ Column.seen (board (u++s::v)) (t+k) := by
    simp only [Column.seen,←run_add,Nat.add_assoc]
  constructor
  · rintro ⟨k,h⟩
    exact Nat.eq_zero_of_not_pos fun f => Column.silent f _ ((shift k).mp h)
  intro z
  refine ⟨report (u++s::v).length+42-t,(shift _).mpr ?_⟩
  rw [Nat.add_sub_of_le (by omega)]
  exact Column.pulse z

end Rule30.CyclicScan
