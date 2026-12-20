import Rule30.HiddenFollowDeadlineControl

/-!
At every block split of every program, the raw cell at the
documented space-time address controls the suffix and alarm.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open HiddenTile
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

def edit (d : Bool) (u : List Block) (b : Block) (v : List Block) (e : Bool) :=
  let a := u++b::v
  Relay.put (run (board d a) (steps u+1040)) (port (start a) u-373) e

theorem add (u v : List Block) : steps (u++v)=steps u+steps v := by
  induction u with
  | nil => simp [steps]
  | cons b u ih => rw [List.cons_append,steps,steps,ih,Nat.add_assoc]

theorem append (j : Int) (u v : List Block) : port j (u++v)=port (port j u) v := by
  induction u generalizing j with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,port,port,ih]

theorem causal (d : Bool) (u : List Block) (b : Block) (v : List Block) (e : Bool) (s : Nat) :
    detector.fires (run (edit d u b v e) s) ↔
    s+(steps u+1040)=Dock.date (steps (u++b::v)) ∧ eval e (b::v)=true := by
  let a := u++b::v
  let j := start a
  let D := steps a
  let w := Dock.terminal D
  have k : D=steps u+(b.cost+steps v) := by rw [show D=steps (u++b::v) by rfl,add,steps]
  have l : 1040≤b.cost := by unfold Block.cost;omega
  have p : port (b.port (port j u)) v=Dock.port D := by
    have z := start_ok a
    rw [show a=u++b::v by rfl,append,port] at z
    exact z
  obtain ⟨r,h⟩ := loaded j w d (u++b::v)
  conv at h => intro i y; rhs; rw [split]
  obtain ⟨g,m⟩ := travel h r
  conv at m => intro i y; rhs; rw [tape]
  obtain ⟨q,c⟩ := Block.trial m g e
  have z := travel c q
  rw [p,←run_add,show b.cost-1040+steps v=D-(steps u+1040) by omega] at z
  have f := Sentry.reached (k:=steps u+1040) (d:=D) (by omega) z.2 s
  rw [read z.1] at f
  simp at f
  rw [edit]
  rw [run_add]
  exact f

end Rule30.HiddenFollow.Phase.Deadline
