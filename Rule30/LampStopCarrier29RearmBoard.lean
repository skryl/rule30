import Rule30.LampStopCarrier29RearmScript

/-! A finite open-loop installation with common exteriors. All physical counter values remain unknown to the western installer. -/
namespace Rule30.LampStop.Carrier29.Rearm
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

open Three (western)
def startAt (w : List Bool) (v : List Op) := Fan.base w+ticks v
def cutAt (w : List Bool) (v : List Op) := port w+span v
def arm (w : List Bool) (s : Tape) : Row := fun j =>
  if j≤-↑(port w) then (preload (carrier (offset w) (Fan.base w)) s) (-j-↑(port w)).toNat
  else board true w j
def source (w : List Bool) (v : List Op) := arm w (pack v (fun _ => false))
def row (w : List Bool) (v : List Op) : Row := fun j =>
  if j≤-↑(cutAt w v) then false else source w v j

theorem arm_read (w : List Bool) (s : Tape) :
    Machine (frame (arm w s) (Fan.base w)) (port w) (w.count true) s := by
  have a := (visit w []).1
  rw [List.append_nil,date,Carrier29.cost,←Nat.add_assoc] at a
  have f : Arrival (arm w s) (port w) (offset w) (Fan.base w+29*w.count true) :=
    Meter.same a (fun _ l => if_neg (by omega))
  apply common (by unfold port;omega) f
  funext i
  rw [West,drop,western,arm,if_pos (by omega),
    show (-(-↑(port w+i:Nat))-↑(port w):Int).toNat=i by omega]

theorem west_end (w : List Bool) (v : List Op) (j : Int) (l : j≤-↑(cutAt w v)) :
    row w v j=false := if_pos l

theorem east_end (w : List Bool) (v : List Op) (j : Int) (l : (1:Int)-↑(port w)≤j) :
    row w v j=board true w j := by
  rw [row,if_neg (by unfold cutAt;omega),source,arm,if_neg (by omega)]

theorem exterior (w : List Bool) (v : List Op) (j : Int) (l : 19≤j) :
    row w v (j+35)=row w v j := by
  rw [east_end _ _ _ (by omega),east_end _ _ _ (by omega),east_period _ _ _ l]

theorem free (u v : List Bool) (b : Bool) (r : List Op) (i : Nat) (l : i<715) :
    row (u++b::v) r (-↑(2+715*u.length+i:Nat))=(word b (23+5*u.length)).testBit i := by
  rw [east_end _ _ _ (by simp only [port,List.length_append,List.length_cons];omega),index _ _ _ _ _ l]

theorem independent (u v : List Bool) (l : u.length=v.length) (r : List Op)
    (j : Int) (h : j≤-↑(port u)) : row u r j=row v r j := by
  unfold row source arm cutAt port offset Fan.base at *
  rw [if_pos h,l]
  rw [l] at h
  rw [if_pos h]

theorem concat (u v : List Op) (s : Tape) : pack (u++v) s=pack u (pack v s) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,pack,pack,ih]

theorem aligned (w : List Bool) (u v : List Op) :
    Machine (frame (source w (u++v)) (startAt w u)) (cutAt w u)
      (eval u (w.count true)) (pack v (fun _ => false)) := by
  rw [source,concat,startAt,Ruler.add]
  exact Machine.run u (arm_read _ _)

theorem bounds (u v : List Op) : span u≤span (u++v) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons a u ih => rw [List.cons_append,span,span];omega

theorem visit (w : List Bool) (u v : List Op) :
    Arrival (frame (row w (u++v)) (startAt w u)) (cutAt w u) 0 (29*eval u (w.count true)) := by
  apply Meter.same (aligned w u v).live
  have f : ∀j≥(1:Int)-↑(cutAt w u),row w (u++v) j=source w (u++v) j := by
    intro j l
    have := bounds u v
    exact if_neg (by unfold cutAt at *;omega)
  exact Ruler.same f _

theorem pulse_first {x : Row} {n k : Nat} (a : Arrival x n 0 (29*k))
    (u : Nat) (l : u≤k) : frame x (29*u) (1-↑n)=decide (u=k) := by
  by_cases e : u=k
  · subst u
    have f := a.active 0 (by decide +kernel)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show pulse[0]=hot by rfl] at f
    rw [decide_eq_true rfl]
    exact (show ∀v w : Bool,triple v w=hot → w=true by decide) _ _ f
  have f := a.prior (29*u) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,clock_congr (show (0+29*u)%29=0%29 by omega),
    show clock 0=cold by rfl] at f
  rw [decide_eq_false e]
  exact (show ∀v w : Bool,triple v w=cold → w=false by decide) _ _ f

theorem register (w : List Bool) (u v : List Op) (j : Nat) (l : j≤eval u (w.count true)) :
    frame (row w (u++v)) (startAt w u+29*j) (1-↑(cutAt w u))=decide (j=eval u (w.count true)) := by
  rw [Ruler.add]
  exact pulse_first (visit w u v) j l

end Rule30.LampStop.Carrier29.Rearm
