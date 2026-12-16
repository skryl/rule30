import Rule30.DoubleTapePentRadixSevenTurn

/-! The very same three outputs enter the three input contacts of
the following instruction. A replacement of either the branch or the
three output cells is enough to send a different word into that next
instruction. All statements include the complete western program. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first second third)
open Three (word)
open Ivy.Fifo (Word)

abbrev Script := Nat → Word
def stream (p : Script) : Station.Program := fun k => control (p k)
def Ready (x : Row) (p : Script) (n : Nat) (i : Value) :=
  Station.Ready x (stream p) n i
def Consumed (x : Row) (i : Value) :=
  (!x 4)=first i ∧ x 6=second i ∧ x 7=third i ∧
  run x 60474 4190=first i ∧ run x 61800 3578=second i ∧ run x 63126 2966=third i

variable {x : Row} {p : Script} {i : Value} {n : Nat}

theorem Ready.round (g : Ready x p n i) : Round x i (p n) (Station.deck (stream p) (n+1)) :=
  by
    have h := Station.Ready.round (p:=stream p) (n:=n) (x:=x) (i:=i) g
    rw [show stream p n=control (p n) by rfl] at h
    exact h

theorem Ready.next (g : Ready x p n i) :
    Ready (run x period) p (n+1) (update (p n) i) := Station.Ready.advance g

theorem Ready.consumed (g : Ready x p n i) : Consumed x i := by
  have w := g.round.seven
  have z := Three.digits (Station.Ready.round (p:=stream p) (n:=n) (x:=x) (i:=i) g)
  exact ⟨z.1,z.2.1,z.2.2,w.1,w.2.1,w.2.2.1⟩

theorem Ready.link (g : Ready x p n i) :
    run x 65778 1742=run x (period+60474) 4190 ∧
    run x 67104 1130=run x (period+61800) 3578 ∧
    run x 68430 518=run x (period+63126) 2966 := by
  have a := g.round.seven.2.2.2.2
  have b := g.next.consumed.2.2.2
  rw [run_add,run_add,run_add]
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm,a.2.2.trans b.2.2.symm⟩

theorem Ready.after (g : Ready x p n i) (k : Nat) :
    Ready (orbit x k) p (n+k) (state (Station.maps (stream p)) n i k) := Station.Ready.after g k

theorem Ready.serial (g : Ready x p n i) (k : Nat) :
    run x (period*k+65778) 1742=run x (period*(k+1)+60474) 4190 ∧
    run x (period*k+67104) 1130=run x (period*(k+1)+61800) 3578 ∧
    run x (period*k+68430) 518=run x (period*(k+1)+63126) 2966 := by
  rw [Nat.mul_succ,Nat.add_assoc,Nat.add_assoc (period*k) period,
    Nat.add_assoc (period*k) period]
  simp only [run_add x (period*k)]
  exact (g.after k).link

theorem Ready.changeBranch (g : Ready x p n i) (t : Bool) :
    let z := run (switched x t) 5085
    Display (run (switched x t) 1326) 1742 (result (p n) i t) ∧
    Ready z p (n+1) (result (p n) i t) ∧ Consumed z (result (p n) i t) := by
  have r : Ready (run (switched x t) 5085) p (n+1) (result (p n) i t) :=
    g.round.changeBranch t
  exact ⟨(g.round.branch.select t).pins,r,r.consumed⟩

theorem Ready.changeInput (g : Ready x p n i) (a b c : Bool) :
    let z := edited x a b c
    z 2354=enable (p n) (word i a b c) ∧
    Ready (run z 5085) p (n+1) (update (p n) (word i a b c)) ∧
    Consumed (run z 5085) (update (p n) (word i a b c)) := by
  have r : Ready (run (edited x a b c) 5085) p (n+1) (update (p n) (word i a b c)) :=
    g.round.changeInput a b c
  exact ⟨(g.round.accept a b c).value,r,r.consumed⟩

theorem Ready.changeOutput (g : Ready x p n i) (a b c : Bool) :
    Ready (saved x a b c) p (n+1) (word (update (p n) i) a b c) ∧
    run (saved x a b c) 60474 4190=a ∧ run (saved x a b c) 61800 3578=b ∧
    run (saved x a b c) 63126 2966=c := by
  have r : Ready (saved x a b c) p (n+1) (word (update (p n) i) a b c) :=
    g.round.changeOutput a b c
  have h := r.consumed.2.2.2
  obtain ⟨u,v,w⟩ := Three.word_digits (update (p n) i) a b c
  rw [u,v,w] at h
  exact ⟨r,h⟩

end Rule30.HiddenTile.Holly.Home.Radix.Seven
