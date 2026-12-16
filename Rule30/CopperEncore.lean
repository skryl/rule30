import Rule30.CopperAppointments

/-! A periodic upper half-line forces a whole family of translated
copies of any finite experiment that reads the sender, including
packet propagation over a chosen finite number of links. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open DoubleTape (Returns)
open Ruler (frame)
open Queue (Panel launch)
open Pulse (Word)
open CTS (Program)

variable {x : Row} {r : Int} {k : Nat}

theorem returnsAbove {q : Panel} {j : Nat} {v : Word}
    (h : Retains q k x (q.deck j v)) : Returns x (q.tap k) (q.P*2^(k+1)) := by
  intro i l
  have b := h 0 i l
  rw [Ruler.origin,Ruler.origin] at b
  rw [h _ i l,b]
  change q.after (q.deck j v) (2^(k+1)) i=_
  rw [Queue.Panel.deck,q.clock]
  have c : q.tap (k+1)<i := Int.lt_of_lt_of_le (q.decreasing (Nat.lt_succ_self _)) l
  simpa using q.periodic (launch j v) (k+1) 1 i c

/-- Dates in strobe units. W counts cells strictly west of the station. -/
def visit (k W D n : Nat) := D+2^(k+1)*2^(31+W)*(533*n)

theorem visitKey (p : Program) (k W D n : Nat) :
    label p k (visit k W D n)=label p k D := by
  have g : visit k W D n=D+2^k*(533*(2*2^(31+W)*n)) := by
    unfold visit
    rw [Nat.pow_succ,Nat.mul_assoc (2^k),Nat.mul_assoc (2^k),Nat.mul_left_comm _ 533]
  rw [g,revisit]

theorem visitReads (p : Program) {j : Nat} {u : Word} {D : Nat} {b : Bool}
    (a : Reads p j k u D b) (W n : Nat) : Reads p j k u (visit k W D n) b := by
  unfold Reads visit
  dsimp only
  rw [Queue.Panel.deck,Nat.mul_assoc (2^(k+1)),Nat.pow_succ,Nat.mul_assoc (2^k),again,
    show ∀ z, (2*z)%2=0 from fun _ => by omega,show decide (0=1)=false by decide,
    Bool.xor_false]
  exact a

def Movie (x : Row) (r : Int) (W T U : Nat) :=
  ∀ (t : Nat) (i : Int), ↑t≤i+↑W →
    run x (T+t) (port r T+i)=run x (U+t) (port r U+i)

theorem visitMovie (p : Program) (W D n : Nat)
    (h : Returns x r (raw p (2^(k+1)))) :
    Movie x r W (raw p (visit k W D n)) (raw p D) := by
  intro t i l
  have e := (h.deep (31+W)).repeatAt (533*n) (raw p D+t) (r-31+i-↑t) (by omega)
  have a : raw p (visit k W D n)+t=
      raw p (2^(k+1))*2^(31+W)*(533*n)+(raw p D+t) := by
    unfold raw visit
    rw [Nat.mul_add,Nat.add_comm ((Queue.panel p).P*D),Nat.add_assoc]
    simp only [Nat.mul_assoc]
  unfold port
  rw [←a,frame,frame] at e
  rwa [show r-31+i-↑t+↑(raw p (visit k W D n)+t:Nat)=r-31+↑(raw p (visit k W D n))+i
      by omega,show r-31+i-↑t+↑(raw p D+t:Nat)=r-31+↑(raw p D)+i by omega] at e

end Rule30.Copper
