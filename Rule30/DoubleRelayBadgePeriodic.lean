import Rule30.DoubleRelayBadgeBook

/-! A period of queue templates suffices. Local proof obligations can
be checked independently of which initial word is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

namespace Book

variable {p : CTS.Program} (c : Book p)

def Periodic (n r : Nat) := 0<r ∧ ∀ i,n≤i → c.word (i+r)=c.word i ∧ c.move (i+r)=c.move i

theorem repeats {n r : Nat} (h : c.Periodic n r) : Mealy.Repeats c.program n r := by
  refine ⟨h.1,?_⟩
  intro i l;rw [program,program,(h.2 _ l).1,(h.2 _ l).2]

def encoder (n r : Nat) (g : Word → State) := compile c.program n r g

theorem compiled {n r : Nat} (h : c.Periodic n r) (g : Word → State) (q : State)
    (l : g (c.word 0 q)=q) : (c.encoder n r g).row (c.word 0 q)=c.input q := by
  rw [encoder,encoded (c.repeats h),l];rfl

theorem common (q u : State) (j : Int) (l : j< -2 ∨ 31<j) : c.input q j=c.input u j :=
  Stream.exterior _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem edited {x y : State} {i : Nat} {v : Bool}
    (e : c.state x i=pending v) (u : c.state y i=pending (!v)) (b : Option Bool) (t : Nat) :
    report b (FiveRead.read (change c.program x i)) t ↔
      ∃ j,t=Mealy.date j ∧ (c.source (if j<i then x else y) j).tape.head?=b := by
  have a := changedEvents (c.execute x) (c.execute y) e u b t
  change report b (FiveRead.read (change c.program x i)) t ↔ _ at a
  rw [a]
  apply exists_congr
  intro j
  by_cases l : j<i <;>
    simp only [l,if_true,if_false,c.heads,fun q => (c.tracks q j).1]

end Book

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
