import Rule30.WatchHeadCanalEdgeInput

/-! Select by an original prefix and a suffix length.
Every preceding command boundary is common to the two inputs.
The bit to be inspected never enters the timing calculation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Compass.Pulse (Word)
open Age.Writes (prog)

theorem route {p : CTS.Program} {c : Fast.Clock}
    (g : c.Loaded p) {j u : Nat} {w v : Word} (h : c.E+u=launch j (w++v)) :
    Age.Run p c u w.length (u+Latch.Scan.span p j (Queue.limit j (w++v)) w) := by
  induction w generalizing j u v with
  | nil => exact .ready _
  | cons a w ih =>
    rw [Latch.Scan.shift,←Nat.add_assoc]
    refine .step (.inr ⟨g,(c.rawMove g h _).mpr rfl⟩)
      (ih (v:=v++production p j a) (j:=j+3) ?_)
    rw [←Nat.add_assoc,h,List.cons_append,←List.append_assoc]
    exact (Queue.crossed p j a (w++v)).2

def select (w : Word) (l : Nat) : Slot :=
  ⟨⟨max 91 (3*w.length+1),by omega⟩,Age.Pair.stamp prog w l w.length⟩

variable (w v : Word) (b : Bool)

theorem earlier (i : Nat) (h : i≤w.length) :
    let x := (select w v.length).clock b (w++b::v)
    Age.Run prog x 0 i (Age.Pair.stamp prog w v.length i) := by
  intro x
  have g : x.E+0=launch 0 (w.take i++(w.drop i++b::v)) := by
    rw [←List.append_assoc,List.take_append_drop,Nat.add_zero];rfl
  have f := route (c:=x) ((select w v.length).a.loaded _ _ _) g
  rw [←List.append_assoc,List.take_append_drop,Queue.limit,List.length_append,List.length_cons,
    List.length_take,Nat.min_eq_left h,Nat.zero_add,Nat.zero_add,
    show w.length+(v.length+1)=w.length+1+v.length by omega] at f
  exact f

theorem inspected (h : 30≤w.length) :
    let s := select w v.length
    let x := s.clock b (w++b::v)
    Age.Run prog x 0 w.length s.u ∧
    x.tap (3*w.length+1)+↑(x.P*s.u)=0 ∧
    x.row s.u (x.tap (3*w.length+1))=(!b) ∧
    (∀ t<x.P*s.u, ¬detector.fires (run x.x t)) ∧
    (detector.fires (run x.x (x.P*s.u)) ↔ b=true) ∧
    (detector.eventually x.x ↔ b=true) := by
  intro s x
  have d : s.a.j=3*w.length+1 := Nat.max_eq_right (by omega)
  have q := s.contact b (w++b::v)
  rw [d] at q
  exact ⟨earlier w v b _ (Nat.le_refl _),q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
