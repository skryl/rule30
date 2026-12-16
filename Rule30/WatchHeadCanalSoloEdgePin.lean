import Rule30.WatchHeadCanalSoloEdgeRead

/-! The second generated pin alone selects the outcome on
either of the two possible six-bit continuations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

def lowerPath (b : Bool) := if b then
  [123,119,114,112,107,104,98,94,88,82,76,68,65,59,56,51,35]
  else [127,123,120,116,111,106,98,94,88,82,76,68,65,59,56,51,35]
def upperPath (b : Bool) := if b then
  [126,123,116,109,104,99,94,88,84,77,70,66,61,56,32]
  else [127,124,121,116,113,107,103,97,91,85,81,76,72,65,32]

theorem lowerCert (b : Bool) : path 32 131 (target b false) (lowerPath b)=true ∧
    agree 35 (roll (target b false) 17) (Retry.slot true)=true := by
  cases b <;> decide +kernel

theorem upperCert (b : Bool) : path 32 131 (target b true) (upperPath b)=true ∧
    agree 32 (roll (target b true) 15) closed=true := by
  cases b <;> decide +kernel

variable {x : Row} {j : Int} {b p : Bool}

theorem pinSend (h : Prefix x j 131 (target b false)) :
    Retry.Ready (run x 187) (j+17) true := by
  have g := (follow h (lowerCert b).1).1
  rw [show (lowerPath b).length=17 by cases b <;> decide,
    show endWidth 131 (lowerPath b)=35 by cases b <;> decide] at g
  exact g.shorten (by decide) (lowerCert b).2

theorem pinHold (h : Prefix x j 131 (target b true)) (l : 137≤j) : Quiet x j := by
  have f := follow h (upperCert b).1
  rw [show (upperPath b).length=15 by cases b <;> decide,
    show endWidth 131 (upperPath b)=32 by cases b <;> decide] at f
  intro t
  by_cases d : t<165
  · have q := f.2 (t/11) (by omega)
    rw [show t=11*(t/11)+t%11 by omega,run_add,q.shield _ 0 (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega
  have q := f.1.shorten (by decide) (upperCert b).2
  have z : Present (run x 165) (j+15) true := ⟨q.west,q.packet⟩
  have v := Gate.quiet _ _ (by omega : 11≤j+15) z (t-165)
  rw [←run_add,show 165+(t-165)=t by omega] at v
  rw [v];unfold beatAt Steer.wall Steer.base;congr 2;omega

def reset (x : Row) (j : Int) (p : Bool) : Row :=
  fun i => if i=j+124 then p else x i

theorem switch (h : Prefix x j 131 (target b b)) (p : Bool) :
    Prefix (reset x j p) j 131 (target b p) := by
  refine ⟨?_,?_⟩
  · intro i hi;rw [reset,if_neg (by omega),h.west i hi]
  intro i hi
  by_cases g : i=124
  · subst i;rw [reset,if_pos (by omega)];cases b <;> cases p <;> decide +kernel
  rw [reset,if_neg (by omega),←h.packet i hi]
  exact (show ∀p b,∀u : Fin 131,u.val≠124 →
    (target b p).testBit u.val=(target b b).testBit u.val
    by decide +kernel) p b ⟨i,hi⟩ g

theorem decision (h : Prefix x j 343 (source b)) (l : 137≤j) (p : Bool) :
    Alarm (reset (run x 440) (j+40) p) ↔ p=false := by
  have a := switch (arrives h) p
  cases p
  · exact ⟨fun _ => rfl,fun _ => Retry.later ((pinSend a).report (by omega))⟩
  exact ⟨fun g => False.elim (Armed.quiet (pinHold a (by omega)) g),fun g => Bool.noConfusion g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
