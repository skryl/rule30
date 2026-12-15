import Rule30.TwoSixValveSquareContinue

/-!
Every completed source instruction offers a causal branch point.
The one-tick warning does not depend on the branch. Only one cell
is changed. A new lock preserves that changed bit through recovery,
and the ensuing dispatch uses exactly its opposite decision.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Port Listen)
open Dual (Encodes Dispatch)
open Dual.Pulse (Effect Warning altered)
variable {m : Nat}

structure Switch (s : Board) (p : Table m) (v : Machine (count m)) (c : Ray.State m)
    (z : Line) : Prop where
  state : Represents s v c
  listen : Listen s v.port z
  room : 2+Dual.Pulse.index (table p) v<v.port.width
  warning : ∃ u b lag value,
    Effect s (table p) u v 1 b z lag value ∧
    Warning (Dual.Pulse.actual s) b z lag value v.port.now ∧
    Warning (altered s (table p) v z 1) b z lag value v.port.now
  restore : ∀ r, (reg c (axis (table p) v)=0 ↔ 0<r) →
    ∃ q, Restored s (table p) v z 1 c r q

variable {s : Board} {p : Table m} {c : Ray.State m} {n : Nat} {z : Line}
variable {u v q y : Machine (count m)}

theorem width {m : Nat} {v : Machine m} {p : Table m} {c : Ray.State m}
    (e : Encodes s v (active p c n)) : v.digits=c.x+c.y+1+n := by
  rw [e.digits,active,(Finite.trajectory p (start c) n).2,start,size]

theorem switch_at (h : Calibrated s) (r : Head s)
    (t : Dispatch s (table p) u v) (f : Track.Valid s u.port)
    (a : Represents s v c) (l : 3≤v.digits) : ∃ z, Switch s p v c z := by
  obtain ⟨_,g,_⟩ := a.entry
  obtain ⟨b,z,lag,value,e⟩ := Dual.Pulse.intervention h t g f (d:=1) (by omega)
  have x := Dual.Pulse.aperture g e.request (table p) (d:=1) (by omega)
  have k := e.request.width
  exact ⟨z,a,e.request.listen,by omega,⟨u,b,lag,value,e,Dual.Pulse.warning h g l e.request _⟩,
    fun _ y => repair h r a e.request.listen (by omega) y⟩

theorem available (h : Calibrated s) (r : Head s)
    (g : Reach s (table p) (config c) (2*(n+1)) v) :
    ∃ z, Switch s p v (iterateSource (Two.step p) c (n+1)) z := by
  have a := represents_at h r g
  have l := width (represents h r g)
  rw [Nat.mul_succ] at g
  cases g with
  | more x t =>
    exact switch_at h r t (represents h r x).record.choose_spec.1.valid a (by omega)

theorem available_again (h : Calibrated s) (r : Head s)
    (g : Encodes s q (start (config c))) (f : Continue s (table p) q (2*(n+1)) v) :
    ∃ z, Switch s p v (iterateSource (Two.step p) c (n+1)) z := by
  have a := again r g f
  have l := width (f.valid r g)
  rw [Nat.mul_succ] at f
  cases f with
  | more x t =>
    exact switch_at h r t (x.valid r g).record.choose_spec.1.valid a (by omega)

theorem Switch.control (h : Calibrated s) (e : Switch s p v c z)
    (l : Dual.Pulse.conditional ((table p) v.pc)) {r : Nat}
    (g : Restored s (table p) v z 1 c r q) :
    ∃ u, Listen (changed s (table p) v z 1) q.port u ∧
      (Dual.branch (changed s (table p) v z 1) q u (table p)).2≠(Dual.branch s v z (table p)).2 := by
  obtain ⟨u,f⟩ := g.data.listen
  exact ⟨u,f,by rw [g.receive h e.listen f];exact Dual.Pulse.changed s z 1 l⟩

theorem Restored.reusable {r : Nat} (g : Restored s (table p) v z 1 c r q) (n : Nat) :
    let t := changed s (table p) v z 1
    ∃ w u, Continue t (table p) q (2*(n+1)) w ∧
      Switch t p w (iterateSource (Two.step p) (revised (table p) v c r) (n+1)) u := by
  obtain ⟨w,f⟩ := continues g.edge.headed (table p) g.data (2*(n+1))
  obtain ⟨u,e⟩ := available_again g.edge.good g.edge.headed g.data f
  exact ⟨w,u,f,e⟩

end Rule30.Two.Six.Valve.Square
