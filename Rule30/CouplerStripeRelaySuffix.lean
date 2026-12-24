import Rule30.CouplerStripeIgnitionResult

/-! Every slot in the same two-lane field can act as a
receiver. Its own two bits precede a suffix carrying a new query.
All of these suffixes execute in parallel on the original orbit. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def start (i : Nat) : Int := 12*(↑i+1)
def site (i : Nat) : Int := 17+12*↑i
def row (p : Code) (i : Nat) := offset (wire p) (start i)
def tail (p : Code) (i : Nat) : Code := fun k => p (i+1+k)

theorem cell (p : Code) (i t : Nat) (j : Int) :
    ray (row p i) t j=run (wire p) t (start i+↑t+j) := by
  rw [row,ray,Stripe.offsetRun,offset,offset]
  congr 1
  omega

theorem literal (p : Code) (i : Nat) :
    row p i 5=(p i).1 ∧ row p i 6=(p i).2 ∧
    wire p (site i)=(p i).1 ∧ wire p (site i+1)=(p i).2 := by
  have e := Duplex.pins p i
  rw [show origin i+6=site i by unfold origin site;omega,
    show origin i+7=site i+1 by unfold origin site;omega] at e
  rw [row,offset,offset,show 5+start i=site i by unfold start site;omega,
    show 6+start i=site i+1 by unfold start site;omega]
  exact ⟨e.1,e.2,e⟩

private theorem baseAt (i : Nat) (j : Int) (l : 7≤j) :
    base (j+start i)=base j := by
  have v : base j=carrier (j-11) := by
    by_cases e : j≤10
    · rcases show j=7 ∨ j=8 ∨ j=9 ∨ j=10 by omega with rfl|rfl|rfl|rfl <;> rfl
    rw [base,if_neg (by omega),if_neg e]
  rw [v,base,if_neg (by unfold start;omega),if_neg (by unfold start;omega),carrier,carrier]
  exact congrArg (fun r : Int => decide (r=2 ∨ r=4))
    (show (j+start i-11)%6=(j-11)%6 by unfold start;omega)

theorem suffix (p : Code) (i : Nat) : Tail (row p i) (wire (tail p i)) 7 := by
  intro j l
  rw [row,offset,wire,wire]
  rw [if_neg (by unfold start;omega),baseAt i j l]
  by_cases h : j<17
  · rw [if_pos (show j-17<0 by omega),if_neg (by unfold start;omega),if_neg (by unfold start;omega)]
  rw [if_neg (show ¬j-17<0 by omega),show (j+start i-17)%12=(j-17)%12 by unfold start;omega,
    show ((j+start i-17)/12).toNat=i+1+((j-17)/12).toNat by unfold start;omega]
  rfl

theorem reported {p : Code} {i k : Nat} (h : First (tail p i) k) :
    Report (row p i) (date k) ∧ read (row p i) (date k)=p (i+1+k) := by
  have g (t : Nat) : signal (row p i) t=signal (wire (tail p i)) t := by
    have e := Stripe.rayTail (suffix p i) t 10 (by decide)
    rw [ray,offset,ray,offset,Int.add_comm 10] at e
    exact e
  have a := h.open.report
  refine ⟨⟨a.1,by rw [g];exact a.2.1,fun t l r => by rw [g];exact a.2.2 _ l r⟩,?_⟩
  rw [Duplex.read,g,g]
  exact h.open.decode

theorem silent {p : Code} {i : Nat} (h : ∀j,i<j → p j=(false,false))
    (t : Nat) (u : 6≤t) : signal (row p i) t=false := by
  have e := Stripe.rayTail (suffix p i) t 10 (by decide)
  rw [ray,offset,ray,offset,Int.add_comm 10] at e
  rw [signal,e]
  exact Duplex.silent (p:=tail p i) (fun j => h _ (by omega)) t u

end Rule30.WriteChain.Relay
