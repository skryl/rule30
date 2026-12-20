import Rule30.TrackSpoolDuoPathJoint
import Rule30.LampStopBankDualTape

/-! Timing and the source meaning of the rows. The detector's
possible firing time precedes the very first returning tape panel.
At each first decrement, a row of raw western bits is *exactly*
the selected token bitmap of the left bank of the new tape. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Joint
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop Bank
set_option Elab.async false
set_option maxHeartbeats 500000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
    (q : Fin n) (u v : Twin.Bank)

theorem before (i : Nat) :
    Bank.date (Dual.count u v)<Path.date p q (symbols q u v).length i := by
  rw [size]
  let e := extent p q (u.length+v.length+2)+i
  have l : 61+152*(u.length+v.length+2)≤e := by
    simp only [e,extent,Duo.width,Nat.add_mul]
    omega
  have h : e-20 < 2^(e-20) := Nat.lt_two_pow_self
  have j : 1048576*(e-20)≤2^e := by
    rw [show 2^e=2^20*2^(e-20) by rw [←Nat.pow_add,show 20+(e-20)=e by omega]]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt h)
  change Bank.date (Dual.count u v)<Quad.date e
  simp only [Bank.date,Dual.count,Bank.time,Bank.width,Grid.Revisit.PhaseCounter.Dock.date,
    Grid.Revisit.PhaseCounter.Dock.size,HiddenTile.Turn.report,HiddenTile.Buffer.endTime,
    HiddenTile.Buffer.spanTime,Quad.date,Cross.time]
  omega

variable {u v}

theorem bitmap (a : Twin.Fit s u) (b : Twin.Fit s v)
    (d : Twin.mode (p s.pc)=.prefix) :
    let k := Twin.axis (p s.pc)
    let g := tested p s
    let t := Two.step p s
    let u' := Twin.halve k false u
    let v' := Twin.finish k g (Twin.halve k g v)
    let x := row p s.pc u v
    let m := Dual.count u v
    Twin.advance p (Twin.load s.pc u v)=Twin.load t.pc u' v' ∧
    Dual.tape x m u.length=u'.map (Twin.hit k) ∧
    Twin.Fit t u' ∧ Twin.Fit t v' := by
  have f := Twin.split p s.pc u v (Twin.same a b _) d
  dsimp only at f
  rw [Twin.tested a] at f
  refine ⟨?_, Dual.display p s.pc (west p s.pc u v),
    Twin.leftHalf a d,Twin.rightHalf b d⟩
  rw [Twin.advance,Twin.loadedKind,d,if_pos rfl,f.step,(Twin.release ..).step,←Pair.chosen]
  rfl

end Rule30.TrackSpool.Duo.Twins.Path.Joint
