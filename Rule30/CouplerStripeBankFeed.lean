import Rule30.CouplerStripeDockResult

/-! Two input rails of an arbitrary literal register. The eastern part of its initial row is prepared with a fixed 15-tick light cone and never depends on the contents of the register. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

/-- Positions below 10 are entirely free. -/
def join (p : Code) (y : Row) : Row := fun i =>
  if i<10 then y i else ray (Dock.field p 0) 15 i

def ports (x : Row) (t : Nat) : Bits := (ray x t 10,ray x t 11)

theorem free (p : Code) (y : Row) (i : Int) (l : i<10) :
    join p y i=y i := if_pos l

theorem east (p : Code) (y : Row) :
    Tail (join p y) (ray (Dock.field p 0) 15) 10 :=
  fun _ h => if_neg (by omega)

theorem rails (p : Code) (y : Row) (t : Nat) :
    ports (join p y) t=(ray (Relay.row p 0) (15+t) 5,ray (Relay.row p 0) (15+t) 6) := by
  have u := Stripe.rayTail (east p y) t
  have a (d : Int) (l : 0≤d) := Dock.aperture p 0 (15+t) d l
  have b := a 0 (by decide)
  have c := a 1 (by decide)
  rw [Dock.originAt] at b c
  rw [ports,u 10 (by decide),u 11 (by decide),←Stripe.rayAdd]
  exact Prod.ext b c

theorem steady (t : Nat) : Splice.drive Dock.pair (15+t)=Dock.pair := by
  rw [Splice.drive,if_neg (by omega)]
  split <;> rfl

theorem quiet (y : Row) (t : Nat) :
    ports (join (Dock.quiet Dock.pair) y) t=Dock.pair := by
  have h := (Dock.always Dock.pair 0 (15+t+1) (by omega)).drives (15+t) (by omega)
  rw [Dock.originAt,steady] at h
  have u := Stripe.rayTail (east (Dock.quiet Dock.pair) y) t
  rw [ports,u 10 (by decide),u 11 (by decide),←Stripe.rayAdd]
  exact h

theorem support {p : Code} {w : Nat} (h : Dock.bounded p w) (y : Row) :
    Tail (join p y) Stripe.blank ↑(Dock.edge 0 w) := by
  have e := Stripe.rayTail (Dock.vanish h 0) 11
  rw [←Stripe.rayAdd] at e
  have f := Stripe.finiteRay (x:=Stripe.blank) (a:=0) (m:=0)
    (fun _ _ => rfl) 11
  intro i l
  rw [east p y i (by unfold Dock.edge at l;omega),e i l]
  exact f i (by unfold Dock.edge at l;omega)

end Rule30.WriteChain.Bank
