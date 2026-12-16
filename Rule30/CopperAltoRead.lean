import Rule30.CopperAltoBoard

/-! During the real moving interpretation the tap at launch plus the short or long skip is the literal head. Its initial polarity selects the skip. The appendant comes from the stable physical header. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

open Queue (launch skip)
open HiddenTile.Ivy.Fifo (config)
open Queue.Fast (Clock)

def polarity (c : Clock) (j : Nat) := c.x (c.tap (j+1))

private theorem clean (c : Clock) (j : Nat) (w : Word) :
    c.row (launch (j+3) w) (c.tap (j+1))=polarity c j := by
  obtain ⟨d,e⟩ := Queue.aligned (j+3) w
  have a := c.periodic 0 (j+3) d (c.tap (j+1)) (c.decreasing (by omega))
  rw [Nat.zero_add,←e,c.zero] at a
  exact a

theorem contact (c : Clock) (j : Nat) (b : Bool) (w : Word) :
    c.row (launch j (b::w)+skip j false) (c.tap (j+1))=(polarity c j ^^ b) := by
  cases b
  · rw [Queue.pop,clean,Bool.xor_false]
  rw [show launch j (true::w)+skip j false=launch (j+3) w+2^(j+1) by
    rw [←Queue.pop j true w,skip,skip];simp [Nat.add_assoc],
    Bool.eq_not_of_ne (c.front _ _).1,clean,Bool.xor_true]

theorem actual (c : Clock) (j : Nat) (b : Bool) (w : Word) :
    c.row (launch j (b::w)+skip j (polarity c j)) (c.tap (j+1))=b := by
  cases e : polarity c j with
  | false => rw [contact,e,Bool.false_xor]
  | true =>
    have a := contact c j b w
    rw [show launch j (b::w)+skip j false=launch j (b::w)+skip j true+2^(j+1) by
      simp [skip,Nat.add_assoc],Bool.eq_not_of_ne (c.front _ _).1,e] at a
    exact Bool.not_inj (a.trans (Bool.true_xor _))

variable (c : Carrier) (p : CTS.Program) (w : Word)

def age (i : Nat) := launch (3*i) (line p w i)
def whenAt (i : Nat) := c.period*age p w i+1
def direct (i : Nat) := c.period*(age p w i+skip (3*i) (polarity c.clock (3*i)))+1
def point (i : Nat) (t : Nat) := c.clock.tap (3*i+1)+↑t

theorem source (i : Nat) (alive : line p w i≠[]) :
    c.clock.State (config p w i) (age p w i) ∧
    (∀j v,c.clock.parse (Ruler.frame c.row (whenAt c p w i)) j v=true ↔
      j=3*i ∧ v=line p w i) := by
  have a : c.clock.E+age p w i=launch (3*i) (line p w i) := Nat.zero_add _
  refine ⟨⟨3*i,?_,a⟩,?_⟩
  · have e : (config p w i).phase=cursor p i := HiddenTile.Ivy.Fifo.phase alive
    rw [e]
    apply Fin.ext
    change i%p.size=3*i/3%p.size
    rw [show 3*i/3=i by omega]
  intro j v
  rw [whenAt,←c.clockAt]
  exact c.clock.parsed a j v

theorem raw (a : line p w i≠[]) :
    run c.row (direct c p w i) (point c i (direct c p w i))=heads p w i := by
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil a
  change Ruler.frame _ _ _=_
  rw [direct,←c.clockAt,age,heads,e]
  exact actual ..

theorem faithful (e : c.clock.Enabled p) (a : line p w i≠[]) :
    ∃d,0<d ∧
      (∀n,c.clock.Move p.size (Queue.data p).length
        (Ruler.frame c.row (whenAt c p w i)) n ↔ n=d) ∧
      whenAt c p w (i+1)=whenAt c p w i+c.period*d := by
  obtain ⟨b,t,f⟩ := List.exists_cons_of_ne_nil a
  have z : c.clock.E+age p w i=launch (3*i) (b::t) := by rw [age,f];exact Nat.zero_add _
  refine ⟨Queue.cost p (3*i) b t,(Queue.crossed ..).1,?_,?_⟩
  · intro n
    rw [whenAt,←c.clockAt]
    exact c.clock.move e z n
  have g : age p w (i+1)=age p w i+Queue.cost p (3*i) b t := by
    rw [age,age,ForwardLoom.Spur.Walker.symbols p w i b t f,f,
      Nat.mul_succ,←(Queue.crossed p (3*i) b t).2]
  rw [whenAt,whenAt,g,Nat.mul_add]
  omega

end Rule30.Copper.Alto
