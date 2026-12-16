import Rule30.TrackLyricIntervalAlarm

/-! The physical head carries the complement of every selected
original letter. At that same instant the saved bit still records
only the previous letters. One slot later it includes this letter. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid.Fifo
set_option Elab.async false
set_option maxHeartbeats 1250000

variable {w : Word} {i : Nat}

theorem position (w : Word) (i : Nat) (l : 4*i+3<w.length) :
    (pad true w)[6*i+4]?=w[4*i+2]?.map Bool.not ∧
    Cyclic.count (pad true w) (6*i+4)=((selected w).take i).count false := by
  induction w using pad.induct generalizing i with
  | case1 a b c d w ih =>
    rw [pad,selection]
    cases i with
    | zero =>
      cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl⟩
    | succ i =>
      simp only [List.length_cons] at l
      obtain ⟨q,r⟩ := ih i (by omega)
      rw [show 6*(i+1)+4=6*i+4+2+2+2 by omega,
        show 4*(i+1)+2=4*i+2+1+1+1+1 by omega]
      constructor
      · simpa only [List.getElem?_cons_succ] using q
      rw [pairCount,pairCount,pairCount,r,List.take_succ_cons,List.count_cons]
      cases c <;> simp
  | case2 w g =>
    exfalso
    match w with
    | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons,List.length_nil] at l;omega
    | a::b::c::d::w => exact g _ _ _ _ _ rfl

theorem read (h : w.length%4=1) (u : Word) (l : 4*i+2<w.length) :
    let X := (mount w).row u
    let k := 6*i+4
    let x := run X (524288*k)
    let y := run X (524288*(k+1))
    x 7=(!w[4*i+2]) ∧
    (x 2=true ↔ ((selected w).take i).count false=0) ∧
    y 2=(x 2 && w[4*i+2]) := by
  obtain ⟨q,r⟩ := position w i (by omega)
  have s : 6*i+5<(pad true w).length := by rw [(layout true w h).1];omega
  have z : 6*i+4<(pad true w).length := by omega
  rw [List.getElem?_eq_getElem z,List.getElem?_eq_getElem l] at q
  have q : (pad true w)[6*i+4]=(!w[4*i+2]) := Option.some.inj q
  obtain ⟨a,b⟩ := registers (w:=w) u z
  have c := (registers (w:=w) u s).2
  dsimp only
  refine ⟨a.trans q,?_,?_⟩
  · rw [b,Cyclic.flag,r]
    by_cases e : ((selected w).take i).count false=0
    · rw [e];decide
    rw [decide_eq_true (by omega)]
    exact iff_of_false (by decide) e
  rw [b,c,Cyclic.update z,q,Cyclic.active,decide_eq_true (by omega : (6*i+4)%2=0)]
  simp

end Rule30.TrackLyric.Interval
