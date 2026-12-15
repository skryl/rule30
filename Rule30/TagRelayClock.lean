import Rule30.TagRelayOrbit
import Rule30.HiddenTileHollySeam

/-! The two-input borrow occupies the end of the preceding spin section.
This closes the comparison at tick zero. The quiet orbit already has
the full six-rule period there, with no unobserved startup interval. -/
namespace Rule30.TagRelay

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Queue.Six (program)
open Routing.Op (LeftEq readied)
open Recurrent (frame frame_add frame_zero toggle)

def trace (x : Row) (edit : Bool) : Nat → Row :=
  if edit then intervene x 4 else run x

def clock (t : Nat) := rhythm feed (t+417127)

variable {x y : Row} {f : Feed} {a b edit q : Bool} {t : Nat}

theorem cyclic : Repeats feed 0 6 := Queue.cyclic program

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem closed : Direct.Closed (feed 5) := by
  let c := operations (control (feed 5))
  exact ⟨c.take (c.length-12),by decide +kernel⟩

private theorem pass (n : Nat) (a : LeftEq x (batch (spins n) y)) :
    LeftEq (frame x n) y := by
  induction n generalizing x with
  | zero =>
    rw [frame_zero]
    exact a
  | succ n ih =>
    have c : LeftEq x ((command 327684).load (batch (spins n) y)) := a
    have e := (readied (shielded spin_safe) c).2
    rw [Nat.add_comm,frame_add]
    apply ih
    intro j l
    have z := e j l
    change run x 13 (j+13-19)=_ at z
    rw [show j+13-19=j-6*↑(1:Nat) by omega] at z
    exact z

private theorem shared (h : Inputs x f a b) (i : Int) (l : i<39) :
    x i=run (Direct.row f 0) 61 i := by
  have ref : LeftEq (view (Direct.row f 0) 72)
      (batch (spins 4) ((command 327684).load (wire f))) := (Direct.mounted f 0).base
  have g := pass 4 ref
  rw [h.low _ (by omega),show 61=52+9 from rfl,run_add]
  apply light_cone
  intro j _ u
  have e := g (j-48) (by omega)
  rw [frame,Fir.view_run,view,show 72+(j-48-6*↑(4:Nat))=j by omega] at e
  rw [base,if_pos (by omega)]
  exact e.symm

theorem clock.periodic (t : Nat) : clock (t+417222)=clock t := by
  rw [clock,clock,show t+417222+417127=t+417127+period*6 by unfold period;omega,
    rhythm.cycle cyclic]

theorem clock.high (k : Nat) : clock (95+mark k)=true := by
  rw [clock,show 95+mark k+417127=mark k+period*6 by unfold period;omega,
    rhythm.cycle cyclic,rhythm.high]

theorem Inputs.track (h : Inputs x feed a b) (edit : Bool) :
    Track (trace x edit) 95 (debit a b ^^ edit) := by
  cases edit
  · rw [Bool.xor_false];exact natural h.socket (by decide)
  rw [Bool.xor_true];exact changed h.socket (by decide)

theorem Inputs.early (h : Inputs x feed a b) (edit : Bool) (l : t<95) :
    trace x edit t sensor=clock t := by
  have e : trace x edit t sensor=run x t sensor := by
    rw [trace]
    split
    · rw [intervene]
      split
      · rfl
      rename_i s
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt s)
      rw [Nat.add_sub_cancel_left,run_add]
      apply light_cone
      intro j _ u
      rw [toggle,if_neg (by unfold sensor at u;omega)]
    rfl
  have r := Direct.mounted feed 0
  rw [e,show run x t sensor=run (run (Direct.row feed 0) 61) t sensor from
    light_cone (fun j _ u => shared h j (by unfold sensor at u;omega)),
    ←run_add,←r.initial (k:=5) cyclic closed (by omega : 61+t≤156),
    show 61+t+period*(5+1)=156+(t+417127) by unfold period;omega,run_add]
  exact Decidable.byContradiction fun b => by
    have z := (r.after.trace (t+417127)).mp b
    unfold period at z
    omega

theorem Inputs.column (h : Inputs x feed a b) (edit : Bool) (t : Nat) :
    trace x edit t sensor≠clock t ↔ lost 95 (debit a b ^^ edit) t := by
  by_cases l : t<95
  · rw [h.early edit l]
    refine ⟨fun a => False.elim (a rfl),?_⟩
    rintro ⟨_,k,_,e⟩;omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [clock,show 95+s+417127=s+period*6 by unfold period;omega,rhythm.cycle cyclic]
  exact (h.track edit).column s

theorem Inputs.live (h : Inputs x feed a b) (v : (debit a b ^^ edit)=false) (t : Nat) :
    trace x edit (t+417222) sensor=trace x edit t sensor := by
  have e (s : Nat) : trace x edit s sensor=clock s :=
    Decidable.byContradiction fun b => Bool.noConfusion (v.symm.trans
      (((h.column edit s).mp b).1))
  rw [e,e,clock.periodic]

theorem Inputs.first (h : Inputs x feed a b) (v : (debit a b ^^ edit)=true) :
    (∀t,t<209671 → ¬detector.fires (trace x edit t)) ∧
    detector.fires (trace x edit 209671) ∧
    (∀t,t<209997 → trace x edit t sensor=clock t) ∧
    clock 209997=true ∧ trace x edit 209997 sensor=false := by
  have e : clock 209997=true := clock.high 3
  have z := (h.column edit 209997).mpr ⟨v,3,by decide,rfl⟩
  rw [e] at z
  refine ⟨?_,((h.track edit).spatial _).mpr ⟨v,3,by decide,rfl⟩,?_,e,
    Bool.eq_false_iff.mpr z⟩
  · intro t l g
    obtain ⟨_,k,u,d⟩ := ((h.track edit).spatial _).mp g
    unfold anchor period at d
    omega
  intro t l
  apply Decidable.byContradiction
  intro g
  obtain ⟨_,k,u,d⟩ := (h.column edit t).mp g
  unfold mark period at d
  omega

end Rule30.TagRelay
