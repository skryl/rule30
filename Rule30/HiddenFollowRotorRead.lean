import Rule30.HiddenFollowRotorWait

/-!
The first marker at the fixed physical station reports the written A
cell, complemented. The diagnostic trials share this station and date,
with all four independent settings of the previous A and the internal bit.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Gate
open HiddenTile
open Tally (mark)
open Ruler (frame)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)

def start (k : Nat) := 6058+3060*k
def atGate (k : Nat) := start k+374
def rail (k : Nat) : Int := -1194+↑(atGate k)
def station : Int := -1741
def date (k : Nat) := 31172+11940*k
def blocks (k : Nat) := 13+5*k
def route (n : Nat) := List.replicate (2*n) true

theorem rails (n : Nat) (d : Bool) :
    finish (state d) (route n)=state d ∧ elapsed (state d) (route n)=1776*n := by
  induction n with
  | zero => simp [route,finish,elapsed]
  | succ n ih =>
    rw [route,show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,
      finish,finish,elapsed,elapsed,←Nat.add_assoc]
    have e : ((state d).next true).next true=state d ∧
        (state d).cost true+((state d).next true).cost true=1776 := by cases d <;> decide
    rw [e.1,e.2,←route,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

variable {x : Row} {k : Nat}

theorem Hit.alarm (h : Hit x (start k)) : Path.Report x station (date k) false := by
  have c : Cold x (-1194) 50 (route (blocks k)++[true]) := by
    rw [route,←List.replicate_succ']
    exact h.1.2.tail _
  have w := rails (blocks k) true
  rw [show state true=State.high by rfl] at w
  have a : start k+1538+elapsed State.high (route (blocks k))+
      mark (finish State.high (route (blocks k)))=date k := by
    rw [w.2,w.1,show mark State.high=488 by rfl]
    unfold blocks start date
    omega
  have q := Path.station h.high c a (i:=station)
    (by rw [route,length];unfold blocks date station;omega) (by decide)
  rw [w.1] at q
  exact q

def altered (x : Row) (k : Nat) (a b : Bool) :=
  trial (run x (atGate k)) (rail k) a b

theorem Hit.diagnostic (h : Hit x (start k)) (a b : Bool) :
    let z := altered x k a b
    z (rail k+1543)=(a ^^ b) ∧
    Path.Report z station (date k-(atGate k+4)) (!(a ^^ b)) := by
  have e : Input (run x (atGate k)) (rail k) := h.contact
  have c : Cold (altered x k a b) (rail k+4) 434 (route (blocks k)++[true]) := by
    rw [route,←List.replicate_succ']
    exact (after e a b).2 _
  have w := rails (blocks k) (a ^^ b)
  have v : delay (a ^^ b)+elapsed (state (a ^^ b)) (route (blocks k))+
      mark (finish (state (a ^^ b)) (route (blocks k)))=date k-(atGate k+4) := by
    rw [w.2,w.1]
    have f : delay (a ^^ b)+mark (state (a ^^ b))=1648 := by cases a <;> cases b <;> decide
    unfold date atGate start blocks
    omega
  have q := Path.station (exit e a b) c v (i:=station)
    (by rw [route,length];unfold blocks date rail station atGate start;omega)
    (by unfold station rail;omega)
  rw [w.1,show Tap.value (state (a ^^ b))=(!(a ^^ b)) by cases a <;> cases b <;> decide] at q
  exact ⟨written e a b,q⟩

theorem Hit.actual (h : Hit x (start k)) :
    altered x k true false=run x (atGate k+4) ∧
    run x (atGate k+4) (rail k+1543)=true := by
  have z : altered x k true false=run x (atGate k+4) := by
    rw [run_add]
    exact unchanged h.contact
  exact ⟨z,by rw [←z];exact (h.diagnostic true false).1⟩

/-- During a missed query, at this same contact the internal bit stays high. -/
theorem standby (h : Quiet x (atGate k+3)) :
    run x (atGate k+3) (rail k+1543)=true := by
  have u := (h.clock (Nat.le_refl _)).1 346 (by decide)
  rw [frame,body,show (24+(atGate k+3))%34=33 by unfold atGate start;omega,
    show (0:Int)+↑(346:Nat)+↑(atGate k+3:Nat)=rail k+1543 by unfold rail;omega] at u
  exact u.trans (by decide +kernel)

/-- On the untouched answering orbit the pulse sets the internal bit low. -/
theorem Hit.received (h : Hit x (start k)) :
    run x (atGate k+3) (rail k+1543)=false := by
  have e : Input (run x (atGate k)) (rail k) := h.contact
  have z : first (run x (atGate k)) (rail k) true=run x (atGate k) := by
    funext i
    rw [first,Relay.put]
    split
    · subst i;exact (Gate.contact e).1.symm
    rfl
  have w := (line e true).2.2.1
  rwa [later,z,←run_add,show rail k+1542+1=rail k+1543 by omega] at w

end Rule30.HiddenFollow.Phase.Rotor.Gate
