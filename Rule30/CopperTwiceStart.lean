import Rule30.CopperTwicePlate

/-! Rewind only the quiet target. Either initial symbol returns
at the chosen moving ray after the same long waiting interval.
Both inputs have identical western data, right border and header. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Top)
open DoubleTape (Returns)
open Ruler (frame)

def period : Nat := 2^112
def span (n : Nat) := period*n
def date (n : Nat) := span n+11
def pin (n : Nat) : Int := 31-↑(date n)
def base (n : Nat) := Edge.rewind targetRow 38 (date n)
def start (n : Nat) (b : Bool) : Row := fun i => if i=pin n then b else base n i

variable (n : Nat) (b : Bool)

theorem restored : run (base n) (date n)=targetRow := (Edge.restored blank _).1

theorem covered (i : Int) (h : i>(38:Int)-↑(date n)) : base n i=false :=
  (Edge.restored blank (date n)).2 0 (Nat.zero_le _) _ (by omega)

theorem support (i : Int) (l : i>(38:Int)-↑(date n)) : start n b i=false := by
  rw [start,if_neg (by unfold pin;omega),covered n i l]

theorem restoredZone {x : Row} (h : ∀ i>(38:Int)-↑(date n),x i=false)
    (i : Int) (l : -83≤i) : run x (span n) i=x (i-↑(span n)) := by
  have r : Returns x (39-↑(date n)) 1 := by
    intro j u
    change step x (j+↑(1:Nat))=x j
    rw [step,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
    rfl
  have a := (r.deep 112).repeatAt n 0 (i-↑(span n)) (by unfold date;omega)
  rw [Nat.one_mul,Nat.add_zero,Ruler.origin,frame,show 2^112*n=span n from rfl,
    Int.sub_add_cancel] at a
  exact a

theorem inverse : Top (run (base n) (span n)) (-83) (prior false) := by
  have f : Edge.Finite (base n) := ⟨_,covered n⟩
  apply Edge.recoverTop (t:=11) (f.run _)
  intro i
  rw [frame,show (-83:Int)+↑i+↑(11:Nat)= -72+↑i by omega,←run_add,
    show span n+11=date n from rfl,restored,eleven,top]

theorem startTop : Top (start n b) (-83-↑(span n)) (prior b) := by
  intro i
  rw [start,isolated,show (-83:Int)-↑(span n)+↑i= -83+↑i-↑(span n) by omega,
    ←restoredZone n (covered n) _ (by omega),inverse]
  simp only [show (-83:Int)+↑i-↑(span n)=pin n ↔ i=103 by unfold pin date;omega]

theorem header : Top (start n b) (pin n) (rays b) := by
  have a := (startTop n b).higher 103
  rw [show (-83:Int)-↑(span n)+↑(103:Nat)=pin n by unfold pin date;omega,
    show prior b>>>103=rays b by cases b <;> decide +kernel] at a
  exact a

theorem quiet : start n false=base n := by
  have a := inverse n 103
  rw [restoredZone n (covered n) _ (by omega),
    show (-83:Int)+↑(103:Nat)-↑(span n)=pin n by unfold pin date;omega] at a
  funext i
  by_cases e : i=pin n
  · rw [start,e,if_pos rfl,a];decide +kernel
  rw [start,if_neg e]

theorem oneCell (i : Int) :
    start n true i=(start n false i ^^ decide (i=pin n)) := by
  unfold start
  by_cases e : i=pin n <;> simp [e]

theorem aperture : Top (run (start n b) (date n)) (-72) (strip b) := by
  have u : Top (run (start n b) (span n)) (-83) (prior b) := by
    intro i
    rw [restoredZone n (support n b) _ (by omega),
      show (-83:Int)+↑i-↑(span n)= -83-↑(span n)+↑i by omega,startTop]
  intro i
  have z := u.run 11 i
  rw [eleven,frame,show (-83:Int)+↑i+↑(11:Nat)= -72+↑i by omega,←run_add] at z
  exact z

theorem signal : run (start n b) (date n) 31=(!b) := by
  rw [show (31:Int)= -72+↑(103:Nat) from rfl,aperture]
  cases b <;> decide +kernel

end Rule30.Copper.Twice
