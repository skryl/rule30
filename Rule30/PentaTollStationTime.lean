import Rule30.PentaTollStationLine

/-! An equation at every cell on every tick. The only extra
term is OR of a delayed value of that very same cell. -/
namespace Rule30.Penta.Toll.Station.Line
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

theorem initial (l : Line) (x : Row) : l.movie x 0=x := by
  rw [movie,Nat.zero_div,Nat.zero_mod,l.start];rfl

theorem signal (l : Line) (m : Film) (t : Nat) :
    l.voltage m t=true ↔
      ∃k,t=period*(l.D*(k+l.N)) ∧ m (period*k+8) (-1)=true := by
  rw [voltage]
  constructor
  · intro h
    split at h
    next g =>
      refine ⟨l.sender (t/period),?_,h⟩
      rw [←arrives,supplied g.2]
      have e := Nat.mod_add_div t period
      rw [g.1,Nat.zero_add] at e
      exact e.symm
    contradiction
  rintro ⟨k,rfl,g⟩
  rw [←arrives,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by unfold period;decide),
    if_pos ⟨rfl,(l.address k).1⟩,(l.address k).2,g]

theorem tick (l : Line) (x : Row) (t : Nat) (j : Int) :
    let m := l.movie x
    m (t+1) j=(step (m t) j || (decide (j= -1) && l.voltage m (t+1))) := by
  let k := t/period
  let r := t%period
  have a : t=period*k+r := by unfold k r period;omega
  have b : r<period := by unfold r period;omega
  dsimp only
  rw [a,l.within _ _ _ b,Nat.add_assoc]
  by_cases g : r+1=period
  · rw [g,←Nat.mul_succ,show l.movie x (period*(k+1))=l.play x (k+1) from
      l.within x (k+1) 0 (by unfold period;decide),l.received,l.atTurn _ (k+1),l.next]
    rw [show step (run (l.play x k) r)=run (l.play x k) period by rw [←g];rfl,raise]
    by_cases h : j= -1
    · rw [if_pos h,decide_eq_true h];rfl
    rw [if_neg h,decide_eq_false h];simp
  rw [l.within _ _ _ (by omega),voltage,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),
    if_neg (by omega)]
  simp [run]

theorem causal (l : Line) (k : Nat) :
    period*k+8<period*(l.D*(k+l.N)) := by
  have h := l.address k
  have g := earlier h.1
  rw [h.2,arrives] at g
  unfold period
  omega

end Rule30.Penta.Toll.Station.Line
