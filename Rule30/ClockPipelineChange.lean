import Rule30.ClockPipelineArithmetic

/-!
One-site tests of generated flags. Any continuation with a blank
right end can be pulled back to the common initial time. This
existence argument is used only in the proof of the diagnostic.
No pullback is performed by the computer or its alarm.
-/
namespace Rule30.ClockPipeline
open Ruler (frame)
open Quad.Glider.Courier (Below rewind rewind_low rewind_high)
open ClockAlarm (Before wall wall_high Port)

def change (x : Row) (j : Int) : Row := fun i => if i=j then !(x i) else x i

theorem isolated (x : Row) (j i : Int) : change x j i≠x i ↔ i=j := by
  by_cases e : i=j <;> simp [change,e]

theorem Ready.change {x : Row} {cs : Program} {b : Bool} (h : Ready x cs b) :
    Ready (change x (address cs)) cs (!b) := by
  constructor
  · intro i hi
    rw [ClockPipeline.change,if_neg (by omega)]
    exact h.common i hi
  intro i hi
  have table : ∀ s : Bool, ∀ k : Fin 4,
      (if k.val=0 then !((Forward.state s).testBit k) else (Forward.state s).testBit k) =
        (Forward.state (!s)).testBit k := by decide
  simp only [ClockPipeline.change,h.token i hi,show address cs+↑i=address cs ↔ i=0 by omega]
  exact table b ⟨i,hi⟩

def blank : Row := fun _ => false

theorem dark (t : Nat) : frame blank t=blank := by
  induction t with
  | zero => exact Ruler.origin _
  | succ t ih =>
    rw [Ruler.add,ih]; funext i
    rw [Quad.Glider.Courier.tick];rfl

def Bounded (x : Row) : Prop := ∃ k : Int, ∀ i≥k, x i=blank i

theorem prepared_right (cs : Program) (b : Bool) : Bounded (prepared cs b) := by
  refine ⟨address cs+4,?_⟩
  intro i hi
  rw [prepared,if_neg (by omega)]
  have l : Forward.state b<2^4 := by cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem rewind_exists {y : Row} (h : Bounded y) (t : Nat) :
    ∃ z : Row, frame z t=y := by
  obtain ⟨k,e⟩ := h
  refine ⟨rewind blank y k t,?_⟩
  funext i
  by_cases l : i<k
  · exact rewind_low _ _ _ _ _ l
  rw [Ruler.same (rewind_high blank y k t) t i (by omega),dark,e _ (by omega)]

theorem finite_change {x : Row} (h : Bounded x) (t : Nat) (j : Int) :
    Bounded (change (frame x t) j) := by
  obtain ⟨k,e⟩ := h
  refine ⟨max k (j+1),?_⟩
  intro i hi
  rw [change,if_neg (by omega),Ruler.same e t i (by omega),dark]

theorem coincident {x y : Row} {j : Int} {n : Nat} (a : Before x j n) (b : Before y j n)
    (t : Nat) (ht : t≤n) :
    Below (frame (wall x j n) t) (frame (wall y j n) t) j := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,Ruler.origin,wall,wall,Quad.Glider.Courier.paste,
      Quad.Glider.Courier.paste,if_pos hi,if_pos hi]
  | succ t ih =>
    rw [Ruler.add,Ruler.add]
    apply ClockAlarm.next_low (ih (by omega))
    have c := Ruler.same (wall_high x j n) t
    have d := Ruler.same (wall_high y j n) t
    rw [Port,Port,c _ (by omega),c _ (by omega),d _ (by omega),d _ (by omega)]
    exact (a t (by omega)).1.trans (b t (by omega)).1.symm

end Rule30.ClockPipeline
