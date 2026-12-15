import Rule30.DoubleTapePentPrimePersistence
import Rule30.DoubleTapePentStream

/-!
Stationary full adder with direct feedback of both operands.
The packet arriving at the next release encodes the previous
source digit of the triple, plus its carry. In division that
digit is the quotient just produced.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
open Two.Feedback Control Routing.Op
open Prime (Reg index digit)
set_option Elab.async false

def mode (q : Reg) : State := [0,4,3,1][index q]!
def packet (q : Reg) := Pent.label (mode q)
def code (d w : Bool) := (if d then 228259 else 247415)+262144*w.toNat
def tail (d : Bool) := if d then
    [513644,390096,140453,137865,271739,140453,140453,138087,140453]
  else [315802,136205,140453,140453,140453,140453,140453,140453,140453]

def reader (d : Bool) : Front.Receiver where
  code := code d
  rest := tail d
  protect := by cases d <;> constructor <;> decide +kernel
  safe := by decide +revert +kernel
  agree := by decide +revert +kernel
  high := by decide +revert +kernel

private def plan (d w : Bool) (q : Reg) : Dense.Steps := [
  [(10,"1331311"),(12,"33133"),(15,"31333"),(13,"31333"),(13,"13333"),(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333")],
  [(6,"13333"),(9,"31333"),(11,"13333"),(13,"13333"),(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(10,"13333"),(10,"13333"),(11,"13333"),(13,"13333"),(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(8,"1313311"),(7,"31333"),(8,"31333"),(10,"31333"),(10,"33313"),(12,"13333"),(12,"33133"),(11,"33331"),(11,"33313"),(10,"13333")],
  [(8,"13333"),(11,"33331"),(12,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331"),(11,"33313")],
  [(4,"13333"),(6,"13333"),(7,"13333"),(6,"33331"),(9,"31333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
  [(12,"1313131"),(11,"13333"),(9,"13333"),(11,"31333"),(13,"13333"),(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333")],
  [(9,"33331"),(10,"31333"),(11,"13333"),(13,"13333"),(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(10,"13333"),(13,"33133"),(13,"13333"),(11,"13333"),(14,"33331"),(15,"31333"),(15,"31333"),(18,"31333"),(18,"13333"),(20,"13333")],
  [(6,"33133"),(8,"31333"),(9,"31333"),(11,"13333"),(13,"31333"),(15,"31333"),(15,"31333"),(18,"31333"),(18,"13333"),(20,"13333")],
  [(10,"13333"),(8,"13333"),(9,"31333"),(11,"13333"),(13,"31333"),(15,"31333"),(15,"31333"),(18,"31333"),(18,"13333"),(20,"13333")],
  [(9,"33331"),(11,"33133"),(12,"13333"),(13,"31333"),(13,"13333"),(14,"31333"),(12,"13333"),(11,"33331"),(10,"33313"),(11,"13333")],
  [(12,"13333"),(11,"13333"),(10,"33133"),(12,"31333"),(13,"13333"),(14,"33313"),(17,"13333"),(16,"13333"),(13,"13333"),(13,"13333")],
  [(5,"13333"),(7,"31333"),(8,"13333"),(9,"13333"),(9,"13333"),(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(13,"13333")],
  [(12,"13333"),(13,"31333"),(16,"13333"),(17,"33331"),(18,"13333"),(20,"13333"),(18,"33313"),(19,"13333"),(17,"13333"),(17,"13333")],
  [(7,"13333"),(7,"13333"),(8,"13333"),(9,"13333"),(9,"13333"),(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(13,"13333")]][8*d.toNat+4*w.toNat+index q]!

set_option maxHeartbeats 5000000 in
private theorem checked (d w : Bool) (q : Reg) :
    Five.check (Pent.encode (mode (Prime.update d w q))) ((reader d).codes w) (plan d w q)
      (Front.size 0 (packet q)) (Front.upper 0 (packet q))=true := by
  rcases q with ⟨a,b⟩
  decide +revert +kernel

theorem count (d b : Bool) : ((reader d).codes b).length=10 := by cases d <;> rfl

def saved (x : Row) := x (-2) && (!x 7 || x 27)
def carry (x : Row) := x (-2) && (!x 7 || !x 27)
def read (x : Row) : Reg := (saved x,carry x)
def flag (x : Row) := x (-2) && x 7

theorem zero (q : Reg) : mode q=0 ↔ q=Prime.empty := by
  rcases q with ⟨a,b⟩;decide +revert +kernel

theorem local_read {x : Row} {q : Reg} (h : Mode x (mode q)) :
    read x=q ∧ flag x=(q.1 ^^ q.2) := by
  have a := h.readout
  unfold read saved carry flag
  rw [Pent.read] at a
  generalize x (-2)=b, x 7=c, x 18=e, x 27=f at a ⊢
  clear h
  rcases q with ⟨p,r⟩
  decide +revert +kernel

structure Pass where
  k : Nat
  div : Bool
  bit : Bool

namespace Pass

def dest (p : Pass) (q : Reg) := Prime.next p.div p.bit q
def device (p : Pass) (y : Row) := (reader p.div).make p.k (!p.bit) y
def pin (p : Pass) (x : Row) := (Front.Receiver.cell p.k).written x
def flip (p : Pass) := {p with bit := !p.bit}

variable {p : Pass} {x y : Row} {q : Reg}

theorem write (a : Five.Held x (p.device y) (packet q)) :
    p.pin x (-1)=digit p.bit q := by
  have e : (!p.bit ^^ Front.active (packet q))=digit p.bit q := by
    have t : ∀ b : Bool, ∀ r : Reg, (!b ^^ Front.active (packet r))=digit b r := by
      intro b r;rcases r with ⟨u,v⟩;decide +revert
    exact t _ _
  exact (Front.Receiver.pin a).trans e

theorem answer (a : Five.Held x (p.device y) (packet q)) :
    Five.Held (Recurrent.frame (p.pin x) 10) y (Pent.encode (mode (p.dest q))) := by
  have h := Front.Receiver.accept (z:=p.pin x) a (fun _ _ _ => rfl)
    (write a) (checked p.div (digit p.bit q) q)
  rw [count] at h
  exact h

theorem switched (a : Five.Held x (p.device y) (packet q)) :
    Five.Held (Recurrent.frame (Recurrent.toggle (p.pin x) (-1)) 10) y
      (Pent.encode (mode (p.flip.dest q))) := by
  have u : Recurrent.toggle (p.pin x) (-1) (-1)=digit (!p.bit) q := by
    rw [Recurrent.toggle,if_pos rfl,write a,(Prime.step p.div p.bit q).2.1]
  have h := Front.Receiver.accept (z:=Recurrent.toggle (p.pin x) (-1)) a
    (fun _ _ e => if_neg e) u (checked p.div (digit (!p.bit) q) q)
  rw [count] at h
  exact h

end Pass
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
