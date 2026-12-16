import Rule30.CopperPadPast

/-! Prepare the same western data on the two branches by rewinding
only the quiet target, then inserting the second input symbol at
one site. A long power-of-two wait returns the finite cone intact. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Top)
open DoubleTape (Returns)
open Ruler (frame)

def pads (n : Nat) := 2*(52+n)
def span (n : Nat) := 2^(5+pads n)
def date (n : Nat) := span n+1
def pin (n : Nat) : Int := 31-↑(date n)
def base (n : Nat) := Edge.rewind (plate false) 35 (date n)
def start (n : Nat) (b : Bool) : Row := fun i => if i=pin n then b else base n i

variable (n : Nat) (b : Bool)

theorem enough : 35≤date n ∧ n<date n := by
  have c := Nat.lt_two_pow_self (n:=5+pads n)
  unfold date span
  unfold pads at *
  omega

theorem restored : run (base n) (date n)=plate false :=
  (Edge.restored (blank false) _).1

theorem covered (i : Int) (l : i>(35:Int)-↑(date n)) : base n i=false :=
  (Edge.restored (blank false) (date n)).2 0 (Nat.zero_le _) _ (by omega)

theorem support (i : Int) (l : i>(35:Int)-↑(date n)) : start n b i=false := by
  rw [start,if_neg (by unfold pin;omega),covered n i l]

theorem strip {x : Row} (h : ∀ i>(35:Int)-↑(date n), x i=false)
    (i : Int) (l : -73≤i) : run x (span n) i=x (i-↑(span n)) := by
  have r : Returns x (36-↑(date n)) 1 := by
    intro j u
    change step x (j+↑(1:Nat))=x j
    rw [step,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
    rfl
  have g := r.deep (5+pads n)
  rw [Nat.one_mul] at g
  have z := g (i-↑(span n)) (by unfold date pads;omega)
  rw [frame,show 2^(5+pads n)=span n from rfl,Int.sub_add_cancel] at z
  exact z

theorem previous : Top (run (base n) (span n)) 29 0x3d := by
  have f : Edge.Finite (base n) := ⟨_,covered n⟩
  apply Edge.recoverTop (t:=1) (f.run _)
  intro i
  rw [frame,show (29:Int)+↑i+↑(1:Nat)=30+↑i by omega,←run_add,
    show span n+1=date n from rfl,restored]
  exact historyTop i

theorem oldPin : base n (pin n)=false := by
  have a := previous n 1
  rw [strip n (covered n) _ (by omega),
    show (29:Int)+↑(1:Nat)-↑(span n)=pin n by unfold pin date;omega] at a
  exact a

theorem standby : start n false=base n := by
  funext i
  by_cases e : i=pin n
  · rw [start,e,if_pos rfl,oldPin]
  rw [start,if_neg e]

theorem oneCell (i : Int) :
    start n true i=(start n false i ^^ decide (i=pin n)) := by
  unfold start
  by_cases e : i=pin n <;> simp [e]

end Rule30.Copper.Pad
