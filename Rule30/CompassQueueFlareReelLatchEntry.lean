import Rule30.CompassQueueFlareReelLatchTable

/-! A single clear at phase seven installs the one-pair boundary in 21 ticks. No bound on the earlier two-pair wait or later one-pair wait is assumed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}

def strip : Nat := 0xf91e0e6c6521e5f3885
def opened (f : Nat → Row) (d : Nat) := Copy.flip (f (early d)) 9

private theorem bits : ∀i : Fin 77, strip.testBit i.val=
    (if -36+(↑i.val:Int)=9 then !(bit (38+(-36+↑i.val)+39*7))
      else bit (38+(-36+↑i.val)+39*7)) := by decide +kernel

theorem Pool.packed (h : Pool f) (d : Nat) : Has (opened f d) (-36) 77 strip := by
  intro i l
  have a := bits ⟨i,l⟩
  dsimp only at a
  rw [a,opened,Copy.flip,h _ _ (by omega),
    same (i:=38+(-36+↑i)+39*↑(early d)) (j:=38+(-36+↑i)+39*7) (by unfold early start;omega)]

theorem Pool.line (h : Pool f) (d : Nat) : Base (opened f d) 9 (47+39*7) := by
  intro i l
  rw [opened,Copy.flip,if_neg (by omega),h _ _ (by omega)]
  exact same (by unfold early start;omega)

private theorem quiet_start : ∀ t : Fin 21,
    (evolve strip t.val).testBit (38-t.val)=clock (7+t.val) := by decide +kernel

theorem Pool.warm (h : Pool f) (d : Nat) (l : t<21) :
    run (opened f d) t 2=clock (early d+t) := by
  have u := ((h.packed d).after t (m:=77-2*t) (by omega)) (38-t) (by omega)
  rw [show -36+↑t+↑(38-t:Nat)=2 by omega] at u
  rw [←u,quiet_start ⟨t,l⟩,clock,clock]
  exact same (by dsimp;unfold early start;omega)

private theorem close : ∀i : Fin 21,(evolve strip 21).testBit i.val=
    bit (44+39*6+(↑i.val-21)) := by decide +kernel

theorem Pool.lock (h : Pool f) (d : Nat) : Guard (run (opened f d) 21) 0 := by
  have z := (h.packed d).after 21 (m:=35) (by decide)
  constructor
  · intro i l
    by_cases g : i< -15
    · rw [Cut.baseRun (h.line d) 21 _ (by omega)]
      exact same (by omega)
    let j : Fin 21 := ⟨(i+15).toNat,by omega⟩
    have w := z j.val (by omega)
    rw [show -36+↑(21:Nat)+↑j.val=i by unfold j;dsimp;omega] at w
    rw [←w,close j]
    exact same (by unfold j;dsimp;omega)
  rw [Cut.chip z (r:=21) (by decide) (by decide)]
  decide +kernel

theorem Pool.kept (h : Pool f) (d t : Nat) : Guard (once f d (early d+21+t)) (t%11) := by
  rw [once,Nat.add_assoc,after,run_add]
  exact (h.lock d).keep t

theorem Pool.one_quiet (h : Pool f) (d : Nat) : Quiet (beat (once f d)) := by
  intro t
  by_cases a : t<early d
  · rw [beat,once,before _ a];exact h.wait t
  by_cases b : t<early d+21
  · obtain ⟨i,rfl⟩ : ∃i : Nat,t=early d+i := ⟨t-early d,by omega⟩
    rw [beat,once,after]
    exact h.warm d (by omega)
  obtain ⟨i,rfl⟩ : ∃i : Nat,t=early d+21+i := ⟨t-(early d+21),by omega⟩
  rw [beat,(h.kept d i).1 _ (by decide),clock]
  exact same (by unfold early start;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
