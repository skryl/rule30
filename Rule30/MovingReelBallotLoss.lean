import Rule30.MovingReelBallotSource

/-!
Whenever the selected bit is high there is a later low challenge.
The uppermost length digit is one and its address lies outside the
tape. The same western field would report on the empty receiver.
-/
namespace Rule30.MovingReel.Ballot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)

variable {u : Word} {h r : Nat} {z : Row}

theorem top (p : 0<u.length) (l : 0<r) :
    candidate u r u.length.log2=some false := by
  have a := Nat.log2_self_le (show u.length≠0 by omega)
  have b := Nat.lt_log2_self (n:=u.length)
  have e : u.length.testBit u.length.log2=true := by
    rw [Nat.testBit_to_div_mod]
    have q : u.length/2^u.length.log2=1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.one_mul];exact a
      rw [Nat.pow_succ,Nat.mul_comm] at b
      exact b
    rw [q];rfl
  have g : u.length≤address r u.length.log2 := by
    rw [address]
    apply Nat.le_trans (Nat.le_of_lt b)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [candidate,e,if_pos rfl,sample,List.getElem?_eq_none g];rfl

theorem loss (e : u.length%2^(h+1)=2^h) (l : 0<r) (x : u[address r h]?=some true) :
    let j := u.length.log2
    let z := run (startAt u r) (143*j)
    h<j ∧ z 9=true ∧ Pins z (some false) ∧ Low z (probe Gauge.base) ∧
      first (probe Gauge.base) 163 ∧ (∀k,¬lit (run z k)) ∧
      Marked (run z 143) Gauge.base := by
  have s : sample u r h=true := by rw [sample,x];rfl
  have p : 0<u.length := by
    have q := Nat.mod_le u.length (2^(h+1))
    rw [e] at q
    have := Nat.two_pow_pos h
    omega
  let j := u.length.log2
  have g : h<j := by
    have w : h<j+1 := enough e
    apply Classical.byContradiction
    intro t
    have d := top p l
    rw [show u.length.log2=h by omega,candidate,digits e (Nat.le_refl _),s] at d
    simp at d
  let v := (stream u r).drop (h+1)
  have a := lookup (r:=r) (Nat.lt_succ_self u.length.log2)
  rw [top p l] at a
  have m : (stream u r).length=j+1 := by simp [stream,j]
  have i : j-h-1<v.length := by rw [show v=(stream u r).drop (h+1) from rfl,List.length_drop,m];omega
  have q : v[j-h-1]?=some (some false) := by
    rw [show v=(stream u r).drop (h+1) from rfl,List.getElem?_drop,show h+1+(j-h-1)=j by omega]
    exact a
  rw [List.getElem?_eq_getElem i] at q
  have d : v=v.take (j-h-1)++[some false] := by
    have y : v.drop (j-h-1+1)=[] := List.drop_eq_nil_of_le (by
      rw [show v=(stream u r).drop (h+1) from rfl,List.length_drop,m];omega)
    have f := List.take_append_drop (j-h-1) v
    rw [List.drop_eq_getElem_cons i,Option.some.inj q,y] at f
    exact f.symm
  have t : run (startAt u r) (143*j)=run (seed (some true::v)) (143*(j-h)) := by
    rw [startAt,rank _ e,s,show 143*j=143*h+143*(j-h) by omega,run_add,(reach _ _).1]
  have w : Marked (run (startAt u r) (143*j)) (seed [some false]) := by
    rw [t,d,show 143*(j-h)=143+143*(v.take (j-h-1)).length by rw [List.length_take];omega,run_add]
    exact (set (clear _)).visit
  exact ⟨g,w.marker,Marked.read (b:=some false) w,w.1,wins _,w.quiet,w.next.1⟩

end Rule30.MovingReel.Ballot
