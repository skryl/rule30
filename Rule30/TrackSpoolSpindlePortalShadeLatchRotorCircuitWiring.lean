import Rule30.TrackSpoolSpindlePortalShadeLatchRotorCircuit

/-! Exact projection of the whole prepared tape, including both operand streams. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two
open RingScan Carry Shadow.Control Counter Growth
open Quartet (Circuit)
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 4200

theorem leadForm : Quartet.Closure.Form lead 1120 839 := by
  have e := Quartet.Closure.Form.ops (Quartet.selector false)
  rw [(Quartet.select false false).1,(Quartet.select false false).2.1] at e
  exact e

def pins (x y z : Bool) (g : List Control.Act) (a : Query) (j : Nat) :=
  if j=4 ∨ j=7 ∨ j=8 ∨ j=12 ∨ j=13 then x
  else if j=9 ∨ j=10 then y
  else if j=3 ∨ j=5 ∨ j=6 then z
  else header false false false g a j

def fixed (g : List Control.Act) := Quartet.Closure.prepare (tick g) (lead (fun _=>false))

def operands (p : Circuit) (u v : Tape) (i : Nat) :=
  let j := i/p.width
  (Quartet.Line.pinout (p.script j) (i%p.width)).read (u j) (v j)

def stencil (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
    (k : Nat) (s : Tape) :=
  Rec.concat (pins x y z g a) (edge g) (Rec.concat (fixed g) 1120
    (Rec.concat (operands p u v) (p.width*k) (Quartet.Closure.prepare (date g p k) s)))

variable (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
  (k : Nat) (s : Tape)

theorem field :
    Quartet.Closure.prepare (tick g+839) (p.body u v k s)=
    Rec.concat (operands p u v) (p.width*k) (Quartet.Closure.prepare (date g p k) s) := by
  have z := p.uniform.layout u v 0 k
  have f : Quartet.Closure.Form (p.body u v k) (p.width*k) (p.time*k) := z
  rw [f.replace (tick g+839) s (fun _=>false)]
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · rename_i hi
    have w : 0<p.width := by
      by_cases q : p.width=0
      · rw [q,Nat.zero_mul] at hi
        omega
      omega
    have e : i/p.width<k := (Nat.div_lt_iff_lt_mul w).2 (by rwa [Nat.mul_comm])
    have h := Circuit.wiring (p:=p) (r:=tick g+839) (by have := Idle.epoch g;omega)
      e (Nat.mod_lt i w) u v (fun _=>false)
    rw [Nat.div_add_mod] at h
    exact h
  rfl

theorem projection : machine x y z g a p u v k s=stencil x y z g a p u v k s := by
  change Rec.concat (header x y z g a) (edge g)
    (Quartet.Closure.prepare (tick g) (lead (p.body u v k s)))=_
  have h : header x y z g a=pins x y z g a := funext (fields x y z g a)
  rw [h,leadForm.replace (tick g) _ (fun _=>false),field]
  rfl

theorem source (j i : Nat) (l : j<k) (w : i<p.width) :
    machine x y z g a p u v k s (site g p j+i)=
      (Quartet.Line.pinout (p.script j) i).read (u j) (v j) := by
  change Rec.concat (header x y z g a) (edge g)
    (Quartet.Closure.prepare (tick g) (lead (p.body u v k s))) (site g p j+i)=_
  rw [site,leadForm.replace (tick g) _ (fun _=>false),
    Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    show edge g+1120+p.width*j+i-edge g-1120=p.width*j+i by omega]
  exact Circuit.wiring (by have := Idle.epoch g;omega) l w u v s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two
