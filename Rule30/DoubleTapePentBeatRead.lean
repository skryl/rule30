import Rule30.DoubleTapePentBeatEnd

/-! Complete trace of site −535 during an enabled or ordinary
literal, including the seam into the next release or final stock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Ruler Routing.Op Two.Feedback
set_option Elab.async false

def Follows (y : Row) (next : Bool) : Prop :=
  if next then ∃ v : Loop,∃ z,LeftEq y (v.make z) else y=Flash.tail

def strip (e b : Bool) (q : State) (next : Bool) (t : Nat) :=
  if t<delay e then (lead e b).testBit t
  else if next=true ∧ period e≤t+533 then seam.testBit (t+533-period e)
  else pulse e q (t-delay e)

variable {x y : Row} {s q : State} {e b next : Bool} {t : Nat}

theorem times (e : Bool) :
    delay e+Quad.time (drift e)=period e ∧ 1053≤delay e ∧ delay e≤1118 ∧
    6201≤period e ∧ period e≤6566 := by cases e <;> decide

theorem impact (a : Down x ((loop e b).make y)) (m : Mode x s) :
    Impact (drift e) (shift (run x (delay e)) (-↑(drift e))) y ((loop e b).next s) := by
  let v := loop e b
  have h := v.device.run (Loop.released (p:=v) a m)
  change Five.Held (Recurrent.frame (port x 41) v.device.cost) (supply v.drift y)
    (v.device.action (label s)) at h
  have u : v.device.cost=size e := (lengths _ _).1
  have w : v.drift=drift e := (lengths _ _).2.2
  rw [w,u,at533,Three.Cards.recurrent_after,Five.Guarded.after_after] at h
  have g := opening (q:=v.next s) (d:=drift e) (y:=y) (by rw [Loop.next,encode_decode];exact h)
    (x:=Five.Guarded.after x (533+13*size e) (781+19*size e))
  rw [Five.Guarded.after_after,show 533+13*size e+455=delay e by unfold delay Flash.elapsed;omega,
    show 781+19*size e+611=delay e+drift e by unfold delay drift Flash.elapsed Flash.drift;omega] at g
  have c : Five.Guarded.after x (delay e) (delay e+drift e)=shift (run x (delay e)) (-↑(drift e)) := by
    funext j
    rw [Five.Guarded.after,shift,shift,frame];congr 1;omega
  rw [c] at g
  exact g

theorem still_phase (e : Bool) (t : Nat) (h : period e≤t+533) :
    plain e (t-delay e)=stock (t+533-period e) (-7-↑(t+533-period e:Nat)) := by
  have z := times e
  unfold plain stock line
  apply bit.same
  unfold Quad.time at z
  omega

theorem late_stock (e : Bool) (t : Nat) (h : period e≤t) :
    plain e (t-delay e)=stock (t-period e) (-535-↑(t-period e:Nat)) := by
  rw [still_phase _ _ (by omega),stock,stock]
  exact bit.same (by omega)

theorem quiet (e : Bool) (q : State) (t : Nat) (l : 135<t ∨ t<135) :
    pulse e q t=plain e t := by rw [pulse,if_neg (by omega)]

theorem full (a : Down x ((loop e b).make y)) (m : Mode x s)
    (f : Follows y next) (l : t<period e) :
    run x t (-535)=strip e b ((loop e b).next s) next t := by
  rw [strip]
  split
  · exact early a ‹_›
  rename_i high
  have z := times e
  let v := shift (run x (delay e)) (-↑(drift e))
  have h := impact a m
  have u : run x t (-535)=frame v (t-delay e) (line e-↑(t-delay e:Nat)) := by
    unfold v
    rw [move,shift,frame,←run_add,Nat.add_sub_of_le (by omega)]
    unfold line
    congr 1
    omega
  rw [u]
  by_cases w : t+533<period e
  · rw [if_neg (by omega)]
    exact middle h (by omega)
  let i := t+533-period e
  have step : t-delay e=Quad.time (drift e)-533+i := by dsimp [i];omega
  have r : frame v (t-delay e) (line e-↑(t-delay e:Nat))=run (wake (drift e) v) i 0 := by
    rw [step,wake_read]
  rw [r]
  cases next with
  | true =>
    rw [if_pos ⟨rfl,by omega⟩]
    obtain ⟨_,_,g⟩ := f
    exact late h g (by dsimp [i];omega)
  | false =>
    change y=Flash.tail at f
    subst y
    rw [if_neg (by simp),quiet _ _ _ (by omega),still_phase _ _ (by omega)]
    exact still h (by dsimp [i];omega)

theorem terminal (m : Flash.End x s) (e : Bool) (t : Nat) :
    run x t (-535)=plain e (period e+t-delay e) := by
  rw [late_stock _ _ (by omega),Nat.add_sub_cancel_left]
  exact m.away _ _ (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
