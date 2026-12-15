import Rule30.DoubleTapePentColumn

/-! A single sample after the packet is written distinguishes zero from
all four nonzero labels. Every other sample follows the same background. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat
variable {x y z : Row} {v : Loop} {s q : State} {t : Nat}

def Answer (x y : Row) (q : State) :=
  Five.Held (shift x (-308)) (supply 464 y) (encode q)

theorem align (x : Row) : shift x (-308)=Five.Guarded.after x 0 308 := by
  funext j
  rw [Five.Guarded.after,shift,shift,Ruler.origin]
  apply congrArg x
  omega

theorem output (h : v.device.cost=10) (a : Down x (v.make y)) (m : Mode x s) :
    Answer (run x 663) y (v.next s) := by
  have g := v.device.run (Loop.released (p:=v) a m)
  change Five.Held (Recurrent.frame (port x 41) v.device.cost)
    (supply v.drift y) (v.device.action (label s)) at g
  rw [Loop.drift,h,at533,Three.Cards.recurrent_after,Five.Guarded.after_after] at g
  rw [Answer,align,Three.Cards.run_after,Five.Guarded.after_after,Loop.next,encode_decode]
  exact g

theorem Answer.cross (a : Answer x y q) :
    Impact (drift true) (shift (run x 455) (-↑(drift true))) y q := by
  have f := opening (q:=q) a
  rw [align,Five.Guarded.after_after] at f
  have h : Five.Guarded.after x (0+455) (308+611)=shift (run x 455) (-↑(drift true)) := by
    funext j
    rw [Five.Guarded.after,shift,shift,frame]
    change run x 455 _=run x 455 (j+ -(464:Int))
    congr 1;omega
  rwa [h] at f

theorem Answer.late (a : Answer x y q) (f : LeftEq y (v.make z))
    (lo : 1118≤t) (hi : t<6566) :
    trace x (t-663)=strip true false q true t := by
  have l : Beat.delay true≤t := lo
  have u : t<Beat.period true := hi
  have n := times true
  let w := shift (run x 455) (-↑(drift true))
  have h := a.cross
  have b : trace x (t-663)=frame w (t-Beat.delay true) (Beat.line true-↑(t-Beat.delay true:Nat)) := by
    unfold w
    rw [move,shift,frame,←run_add,trace,show 455+(t-Beat.delay true)=t-663 by
      rw [show Beat.delay true=1118 by rfl];omega]
    apply congrArg (run x (t-663))
    unfold Beat.line
    omega
  rw [b,strip,if_neg (by omega)]
  by_cases g : t+533<Beat.period true
  · rw [if_neg (by omega)]
    exact Beat.middle h (by omega)
  let i := t+533-Beat.period true
  have step : t-Beat.delay true=Quad.time (drift true)-533+i := by dsimp [i];omega
  rw [step,wake_read,if_pos ⟨rfl,by omega⟩]
  exact Beat.late h f (by dsimp [i];omega)

theorem exceptional (lo : 1118≤t) :
    strip true false q true t=if t=1253 then decide (q=0) else strip true false 1 true t := by
  by_cases e : t=1253
  · subst t
    clear lo
    decide +revert +kernel
  rw [if_neg e,strip,strip,if_neg (show ¬t<Beat.delay true from Nat.not_lt.mpr lo),if_neg (show ¬t<Beat.delay true from Nat.not_lt.mpr lo)]
  have neq : t-Beat.delay true≠135 := by rw [show Beat.delay true=1118 by rfl];omega
  rw [Beat.quiet true q _ (by omega),Beat.quiet true 1 _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
