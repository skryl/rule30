import Rule30.GridRevisitPhaseForkPath
import Rule30.HiddenTileCascade
import Rule30.HiddenTileRelayPulse

/-!
The active-low query is at offset 317 in the next record. Its
514-cell neighborhood is identical for both payloads there. Clearing
the query starts the armed state at the boundary after 238 ticks.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork
open HiddenFollow.Phase HiddenTile
open Relay (play evolve)
open Bridge (Arrival)
open Ruler (frame)

def path (d : Bool) : List Tile :=
  (if d then [Tile.up,.upPass] else [.down,.downPass]) ++
    [.adapter,.rest,.rest,.rest,.rest,.rest,.rest,.rest]
def record (d : Bool) := bits (path d) 4
def word (q d : Bool) := Cascade.change (record d) 317 (!q)
def out (d : Bool) := if d then State.low else State.high
def lag (d : Bool) := if d then 0 else 12
def starter := (word true false)%2^514

set_option maxRecDepth 8192
set_option exponentiation.threshold 13000
set_option maxHeartbeats 10000000

theorem idle (d : Bool) : word false d=record d := by
  cases d <;> decide +kernel

theorem pins (q d : Bool) :
    (word q d).testBit 317=(!q) ∧ (word q d).testBit 5605=(!d) := by
  cases q <;> cases d <;> decide +kernel

theorem dimensions (d : Bool) : width (path d)=12226 ∧ shift (path d)=238 := by
  cases d <;> decide

theorem grab (d : Bool) :
    result (path d) .base=out d ∧ duration (path d) .base=9194+lag d := by
  cases d <;> decide

theorem pass (d a : Bool) :
    result (path d) (out a)=out a ∧ duration (path d) (out a)=9180 := by
  cases d <;> cases a <;> decide

private def asleep : Nat → Bool
  | 0 => true
  | n+1 => decide (eff (play starter n)=pair (4+n)) && asleep n

private theorem checks : asleep 238=true ∧ play starter 238%2^38=State.base.code := by
  decide +kernel

private theorem calm {n i : Nat} (h : asleep n=true) (l : i<n) :
    eff (play starter i)=pair (4+i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [asleep,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : i=n
    · rw [e];exact h.1
    exact ih h.2 (by omega)

variable {x : Row} {j : Int} {d a : Bool} {t : Nat} {s : State}

theorem arm (h : Strip x j 12226 (word true d)) : Arrival x j 4 .base 238 := by
  have z : Strip x j 514 starter := h.trim (by decide)
    (by cases d <;> decide +kernel)
  refine ⟨?_,(evolve z 238).trim (by decide) checks.2,by decide⟩
  intro i l
  exact ⟨_,fun k v => evolve z i k (by omega),calm checks.1 l⟩

theorem route (g : Verified) (h : Strip x j 12226 (record d))
    (a : Arrival x (j+12226) 4 s t) :
    Arrival x j 4 (result (path d) s) (t+duration (path d) s) := by
  obtain ⟨w,u⟩ := dimensions d
  have e : j+12226-↑(width (path d))=j := by omega
  have z := travel (v:=path d) g a (by rw [e,w];exact h)
  rw [e,u] at z
  refine ⟨fun r l => (z.1 r l).rephase (by omega),z.2.1,?_⟩
  rw [←z.2.2];omega

theorem select (g : Verified) (h : Strip x j 12226 (record d))
    (a : Arrival x (j+12226) 4 .base t) :
    Arrival x j 4 (out d) (t+9194+lag d) := by
  have z := route g h a
  rwa [(grab d).1,(grab d).2,←Nat.add_assoc] at z

theorem carry (g : Verified) (h : Strip x j 12226 (record d))
    (v : Arrival x (j+12226) 4 (out a) t) : Arrival x j 4 (out a) (t+9180) := by
  have z := route g h v
  rwa [(pass d a).1,(pass d a).2] at z

theorem adapt (g : Verified) (h : Strip x j 3159 (Tile.adapter.slab 4))
    (v : Arrival x (j+3159) 4 (out a) t) : Arrival x j 24 (out a) (t+2394) := by
  have u := Tile.send (b:=.adapter) g v
    (by rw [show j+3159-↑(Tile.adapter.width)=j by change j+3159-↑(3159:Nat)=j;omega];exact h)
  rw [show j+3159-↑(Tile.adapter.width)=j by change j+3159-↑(3159:Nat)=j;omega,
      show Tile.adapter.next (out a)=out a by cases a <;> decide,
      show Tile.adapter.duration (out a)=2394 by cases a <;> decide] at u
  exact u

end Rule30.Grid.Revisit.PhaseCounter.Fork
