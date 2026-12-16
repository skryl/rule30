import Rule30.ForwardLoomRetryErase

/-! The full sensor trace of the erased packet agrees with that of
a silent phase. This includes the crossing, landing, and all later
ordinary ticks. -/
namespace Rule30.ForwardLoom.Retry
open HiddenTile
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Recurrent (frame)
open Fir (view)
open Bobbin (clear)

variable {x y z : Row} {f : Feed} {n t : Nat}

theorem ordinaryFlight (h : Held z (turn (opcode 5) y) 1) :
    Flight false (frame z 5) 1031 6 y := by
  have u := flying h
  rw [show (opcode 5).alt=false by rfl,show cost (opcode 5).pre=5 by rfl,
      show apply (opcode 5).pre 1=6 by rfl,show load (opcode 5).post y=y by rfl] at u
  exact u

theorem divertedEarly (g : Held x (turn (opcode 5) y) 4) (h : Held z (turn (opcode 5) y) 1)
    (l : t≤952) : run (clear x) t sensor=run z t sensor := by
  by_cases b : t<312
  · apply light_cone
    intro j _ e
    unfold sensor at e
    rw [clear,if_neg (by omega),g.base _ (by omega),h.base _ (by omega)]
  let w := Home.cold (arm 1031 (batch (landing false) y))
  have u : Flight false (frame z 5) 1031 6 y := ordinaryFlight h
  have q := (sent (y:=w) (diverted g).2).base
  have r := (sent (y:=w) u.2).base
  obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le (show 13*(5+19)≤t by omega)
  rw [e,resumed,resumed z,Recurrent.frame_add,Recurrent.frame_add z]
  apply light_cone
  intro j _ c
  unfold sensor at c
  rw [q _ (by omega),r _ (by omega)]

theorem divertedLate (g : Held x (turn (opcode 5) y) 4) (h : Held z (turn (opcode 5) y) 1)
    (l : 952≤t) (u : t≤period) : run (clear x) t sensor=run z t sensor := by
  have a := (diverted g).launching
  have b : Flight false (frame z 5) 1031 6 y := ordinaryFlight h
  let r := t-952
  have w : run (start (frame (clear x) 5)) r (-85)=run (start (frame z 5)) r (-85) := by
    by_cases p : r=486
    · rw [p,a.free.hears (by unfold rail;omega) (by decide),
        b.launching.free.hears (by unfold rail;omega) (by decide)]
    exact a.same b.launching (by unfold r period at *;omega) (by decide) (fun _ => p)
  rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at w
  rw [show t=13*5+(887+r) by unfold r;omega,resumed,resumed z,
    show sensor+6*↑(5:Nat)= -754+ -85 by decide]
  exact w

theorem advanced (g : Aligned x f n 4) (q : f n=opcode 5) :
    Aligned (run (clear x) period) f (n+1) (effect (f n) 1) := by
  have u := g.ready
  rw [q] at u ⊢
  exact recoded u

theorem divertedTrace (g : Aligned x f n 4) (h : Aligned z f n 1) (q : f n=opcode 5)
    (t : Nat) : run (clear x) t sensor=run z t sensor := by
  by_cases a : period≤t
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [run_add,run_add z]
    exact Seven.commonTrace (advanced g q) h.next _
  have u := g.ready
  have v := h.ready
  rw [q] at u v
  by_cases b : t≤952
  · exact divertedEarly u v b
  exact divertedLate u v (by omega) (by omega)

end Rule30.ForwardLoom.Retry
