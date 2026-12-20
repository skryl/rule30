import Rule30.LampStopCarrier29Arrival
import Rule30.LampStopCarrier29Edit

/-! A single edited site at any prefix changes the charged count without corrupting later data. -/
namespace Rule30.LampStop.Carrier29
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

variable {n p : Nat} {x : Row} {u v w : List Bool} {b : Bool}

theorem initial (b : Bool) (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) :
    x (-↑(n+230:Nat))=true ∧ frame x 156 (-↑(n+230:Nat))=b :=
  Edit.pin hn a s

theorem quiet_slot (h : Quiet x n p) (d : Packed x n p (u++b::v)) :
    Slot x (n+715*u.length) b (p+5*u.length) := by
  induction u generalizing n p with
  | nil => simpa using (show Slot x n b p from d.1)
  | cons c u ih =>
    rw [List.cons_append] at d
    obtain ⟨z,g⟩ := d
    rw [List.length_cons,show n+715*(u.length+1)=n+715+715*u.length by omega,
      show p+5*(u.length+1)=p+5+5*u.length by omega]
    exact ih (fun r => z.idle (fun _ _ => h _)) g

def pin (u : List Bool) : Int := -↑(port u+230:Nat)

theorem literal (fire b : Bool) (u v : List Bool) :
    frame (board fire (u++b::v)) (date u) (pin u)=true ∧
    frame (board fire (u++b::v)) (date u+156) (pin u)=(if fire then b else true) := by
  rw [Ruler.add]
  cases fire with
  | true =>
    obtain ⟨h,s,_⟩ := visit u (b::v)
    exact initial _ (by unfold port;omega) h.active s
  | false =>
    let y := board false (u++b::v)
    have z := silent u (b::v)
    have f : Slot y (port u) b (offset u) :=
      quiet_slot (ready false _).forever (placed false _)
    have i := quiet (w:=[b]) (t:=date u) ⟨f,trivial⟩ (fun _ _ => z _)
    have e := (visit u (b::v)).1.aligned
    have m : Packed (frame y (date u)) (port u) 0 [b] := period i e
    obtain ⟨g,_⟩ := m
    refine ⟨(g _ (by decide : 230<715)).trans (Edit.result b).2.1,Edit.dormant ?_ g⟩
    intro r _
    have a := z (date u+r)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at a
    exact a.trans (clock_congr (by omega))

def changed (u v : List Bool) :=
  Edit.raised (frame (board true (u++false::v)) (date u)) (port u)

theorem only (u v : List Bool) (j : Int) :
    changed u v j=(if j=pin u then true else
      frame (board true (u++false::v)) (date u+156) j) := by
  rw [Ruler.add];rfl

theorem extra (u v : List Bool) :
    Arrival (changed u v) (port (u++false::v)) (161+5*v.length) (361+cost v) := by
  let y := frame (board true (u++false::v)) (date u)
  obtain ⟨h,s,f⟩ := visit u (false::v)
  have l : 2≤port u := by unfold port;omega
  have z := Edit.late_signal l h.active s
  obtain ⟨d,e⟩ := Edit.timed z
  have a : Arrival (changed u v) (port u+715) 161 361 := ⟨by decide,d,e⟩
  have g := transmit l h.active s
  have k := quiet (t:=156) f (fun r rlt => visible g (by simp [charge];omega))
  have r : Packed (changed u v) (port u+715) 161 (v++[]) := by
    rw [List.append_nil]
    exact Edit.untouched k (by omega)
  rw [show port (u++false::v)=port u+715+715*v.length by
       simp [port];omega]
  exact (a.through (by omega) r).1

theorem natural (u v : List Bool) (b : Bool) :
    Arrival (board true (u++b::v)) (port (u++b::v)) (offset (u++b::v))
      (date u + charge b + cost v) := by
  have a := (visit (u++b::v) []).1
  rw [List.append_nil] at a
  have e : date (u++b::v)=date u+charge b+cost v := by
    simp only [date,cost,List.length_append,List.count_append]
    have g := cons b v
    unfold cost at g
    omega
  rw [←e]
  exact a

theorem later (u v : List Bool) :
    date u+156+(361+cost v)=date (u++false::v)+29 := by
  simp [date,cost,List.count_cons];omega

end Rule30.LampStop.Carrier29
