import Rule30.CompassQueueFlareDriftMeetCross

/-! A literal 0110 gate on each rail. The corresponding quiet stencil is 0011. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

/-- Low bit at the left edge of the four physical cells. -/
def tile (x : Row) (q i : Nat) := word (run x (trial i)) (point q i-1) 4

theorem active (h : Cut.PulseAt x 9 true) : word (run x 4) 7 4=6 := by
  have u := (Cut.prepare h.1 10).after 4 (m:=31) (by decide)
  rw [Cut.chip u (r:=23) (by decide) (by decide),h.2]
  decide +kernel

theorem generated (s : Sent x p) (l : 0<i) (e : p=q+i) : tile x q i=6 := by
  have h := active (s.meets l e)
  rw [localRow,slideRun,←run_add,slideWord,show 7+offset q i=point q i-1 by
    unfold point;omega] at h
  exact h

theorem idle (q i : Nat) : tile bare q i=12 := by
  apply Cut.packedWord (z:=12)
  intro j l
  rw [Mill.Socket.orbit,same (j:=58+↑j) (by unfold trial point Meet.offset;omega)]
  exact (by decide +kernel : ∀k : Fin 4,(12:Nat).testBit k.val=bit (58+↑k.val)) ⟨j,l⟩

theorem prior (s : Sent x p) (l : q+i<p) : tile x q i=12 := by
  apply Cut.packedWord (z:=12)
  intro j h
  rw [s.unchanged (by unfold trial pos point Meet.offset;omega),←Center.word_bit (run bare (trial i)) (point q i-1) h]
  exact congrArg (fun v : Nat => v.testBit j) (idle q i).symm

/-- An entire eight-bit appendant, read from a single moving interval. -/
def record (x : Row) (q i : Nat) := word (run x (trial i)) (point q i-1) 8

theorem pulse (h : Cut.PulseAt x 9 true) : word (run x 4) 7 8=150 := by
  have u := (Cut.prepare h.1 10).after 4 (m:=31) (by decide)
  rw [Cut.chip u (r:=23) (by decide) (by decide),h.2]
  decide +kernel

theorem marked (s : Sent x p) (l : 0<i) (e : p=q+i) : record x q i=150 := by
  have h := pulse (s.meets l e)
  rw [localRow,slideRun,←run_add,slideWord,show 7+Meet.offset q i=point q i-1 by
    unfold point;omega] at h
  exact h

theorem plain (q i : Nat) : record bare q i=124 := by
  apply Cut.packedWord (z:=124)
  intro j l
  rw [Mill.Socket.orbit,same (j:=58+↑j) (by unfold trial point Meet.offset;omega)]
  exact (by decide +kernel : ∀k : Fin 8,(124:Nat).testBit k.val=bit (58+↑k.val)) ⟨j,l⟩

theorem ordinary (s : Sent x p) (l : q+i<p) : record x q i=124 := by
  apply Cut.packedWord (z:=124)
  intro j h
  rw [s.unchanged (by unfold trial pos point Meet.offset;omega),
    ←Center.word_bit (run bare (trial i)) (point q i-1) h]
  exact congrArg (fun v : Nat => v.testBit j) (plain q i).symm

end Rule30.Copper.Lyre
