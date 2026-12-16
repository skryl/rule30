import Rule30.CouplerTideEncode

/-! Two delivery layouts on the ordinary Drain source. The finite
installation depends on a size parameter. The receiver examines
only site 2 and needs no logical schedule. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

open Column.Heartbeat (intact lost breaks)

variable (n : Nat) (empty b : Bool)

theorem detection :
    let x := (code empty).row (tape n b)
    let stop := Halts next halted (initial program (tape n b))
    (Column.detects x ↔ stop) ∧
    ((∃ t,lost x t) ↔ stop) ∧
    (∀ t,Key.event (run x t) ↔ t=date n empty) ∧
    (∀ t,Dispatch.send (run x t) ↔ ∃ i,eligible n empty b i ∧ t=atTick n b i) := by
  dsimp only
  rw [installed]
  exact ⟨pair n empty b,detector n empty b,opened n empty b,sent n empty b⟩

theorem protection :
    let yes := board n empty true
    let no := board n empty false
    let T := date n empty
    (∀ t≤T,∀ i<front n empty t,run yes t i=run no t i) ∧
    (∀ t≤T,¬fixed (run no t) (front n empty t)) ∧
    (∀ i<pin n empty,run yes T i=run no T i) ∧
    ¬fixed (run no T) (pin n empty) ∧ fixed (run no T) (pin n empty+1) ∧
    breaks yes (alarm n empty) ∧ intact no ∧ atTick n true (finish n)<alarm n empty :=
  ⟨shared n empty,undecided n empty,sameAt n empty,crucial n empty,sealed n empty,
    (active n empty).1,(quiet n empty).1,emptied n empty⟩

theorem placed :
    let c := clock n empty true
    let x := board n empty true
    let T := date n empty
    c.tap (rank n empty+1)+↑T=pin n empty ∧
    (∀ i w,Binary.parse c 3 (Ruler.frame x T) i w=true ↔
      i=rank n empty ∧ w=expected empty) ∧
    run x T (pin n empty)=true ∧ intact (edit n empty true) ∧
    breaks (edit n empty false) (Dispatch.delay T) :=
  ⟨alignment n empty true,visits n empty,physical n empty true,(cancel n empty).1,
    force n empty⟩

theorem emptiedAt (t : Nat) :
    Dispatch.send (run (board n true b) t) ↔
      ∃ i,halted (source n b i) ∧ (∀ j<i,¬halted (source n b j)) ∧ t=atTick n b i := by
  rw [sent]
  exact exists_congr fun _ => and_assoc

end Rule30.Coupler.Tide
