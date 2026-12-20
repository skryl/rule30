import Rule30.LampStopCarrier29FanScan

/-! Raising one generated zero changes every later scheduled gate but leaves its operands recoverable. -/
namespace Rule30.LampStop.Carrier29.Fan
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

variable {x : Row} {n t p h : Nat} {b : Bool} {u v : List Bool}

theorem delayed (u v w : List Bool) :
    Arrival (changed u (v++w)) (port (u++false::v)) (161+5*v.length) (332+cost v+29*1) ∧
    Packed (changed u (v++w)) (port (u++false::v)) (161+5*v.length) w := by
  obtain ⟨h,s,f⟩ := visit u (false::(v++w))
  have l : 2≤port u := by unfold port;omega
  have z := Edit.late_signal l h.active s
  obtain ⟨d,e⟩ := Edit.timed z
  have a : Arrival (changed u (v++w)) (port u+715) 161 361 := ⟨by decide,d,e⟩
  have g := transmit l h.active s
  have k := quiet (t:=156) f (fun r rlt => visible g (by simp [charge];omega))
  have r : Packed (changed u (v++w)) (port u+715) 161 (v++w) := Edit.untouched k (by omega)
  rw [show port (u++false::v)=port u+715+715*v.length by simp [port];omega,
    show 332+cost v+29*1=361+cost v by omega]
  exact a.through (by omega) r

theorem pivot (u v w : List Bool) (i : Int) :
    changed u (v++pairs w) i=(if i=pin u then true else
      frame (load (u++false::v) w) (date u+156) i) ∧
    frame (load (u++false::v) w) (date u+156) (pin u)=false := by
  unfold load
  rw [List.append_assoc,List.cons_append]
  exact ⟨only u (v++pairs w) i,(literal true false u _).2⟩

theorem fixed (u v : List Bool) : date u+156+(332+cost v)=date (u++false::v) := by
  have := later u v
  omega

theorem affected (u v r : List Bool) (b : Bool) (w : List Bool) :
    Gates (changed u (v++pairs (r++b::w))) (332+cost v+1005*r.length)
      (port (u++false::v)+1430*r.length) 1 b := by
  obtain ⟨a,s⟩ := delayed u v (pairs (r++b::w))
  exact stream r (by unfold port;omega) a s

theorem contrast (u v r : List Bool) (b : Bool) (w : List Bool) (op : Op) :
    let x := load (u++false::v) (r++b::w)
    let y := changed u (v++pairs (r++b::w))
    let j := site (port (u++false::v)+1430*r.length) op
    let m := 332+cost v+1005*r.length+age op
    frame x (date u+156+m) j=gate op true b ∧
    frame y m j=gate op false b ∧
    frame y (m+29) j=gate op true b := by
  have a := (execute (u++false::v) r b w op).2
  have d := affected u v r b w op
  have e := fixed u v
  dsimp only
  refine ⟨?_,d.1,?_⟩
  · have f : date (u++false::v)=base (u++false::v)+29*(u++false::v).count true := by
      unfold date cost base
      omega
    rw [show date u+156+(332+cost v+1005*r.length+age op)=
      base (u++false::v)+1005*r.length+29*(u++false::v).count true+age op by omega]
    exact a
  · rw [show 332+cost v+1005*r.length+age op+29=332+cost v+1005*r.length+29*1+age op by omega]
    exact d.2

end Rule30.LampStop.Carrier29.Fan
