import Rule30.DoubleRelayPulseSerialRead

/-! Editing one sign after eleven ticks changes the next measurement but
leaves the column used to time it unchanged. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


def flip (x : Row) (s : Int) : Film := fun t =>
  if t<11 then run x t else run (Recurrent.toggle (run x 11) (s-7)) (t-11)

theorem quiet (x : Row) (s : Int) (t : Nat) (l : t≤13) :
    tap (flip x s) s t=wire x s t := by
  rw [tap,flip,wire]
  split
  · rfl
  have r : run x t=run (run x 11) (t-11) := by
    rw [←run_add,show 11+(t-11)=t by omega]
  rw [r]
  exact light_cone (fun i _ u => by rw [Recurrent.toggle,if_neg (by omega)])

theorem after (m : Nat) (ds : Tape) (x : Row) :
    skip (flip x (site m ds.length)) 13=movie (run (changed m ds x) 2) := by
  funext t
  rw [skip,flip,if_neg (by omega),show 13+t-11=2+t by omega,run_add]
  rfl

variable {x : Row} {m : Nat} {q : Bool} {ds : Tape} {d : Digit}

theorem edited (h : At m x (d::ds) q) :
    let s := site m (d::ds).length
    let r := !OutPort.sign d q
    Read (flip x s) s (13*(d::ds).length) ((q,d)::log ds r) (flow ds r) := by
  let s := site m (d::ds).length
  have p : Bell (tap (flip x s) s) 6 d :=
    bell (b:=ds.isEmpty) (fun t _ l => (quiet x s t (by omega)).trans (signal h t (by omega)))
  have e : tap (flip x s) s 1=false := (quiet x s 1 (by decide)).trans (first h)
  have b : flip x s 0 s=q := h.bit
  have a := read h.force
  rw [←after,←drift m ds.length] at a
  have v := Read.more e p a
  rw [b] at v
  simp only [List.length_cons,Nat.mul_succ,Nat.add_comm (13*ds.length)]
  exact v

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
