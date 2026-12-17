import Rule30.BobbinReachEdge

/-! In the installed 11 run the first launch after birth already lies beyond the alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

def board : Board where
  clock := Pin.clock true true
  shift := Pin.base
  atSite := Pin.hub
  atTick := Pin.shut
  phase := 46
  power := 8
  speed := rfl
  wall := Pin.locked

theorem fast (l : 8≤i) : board.limit i := by
  have f := Nat.pow_le_pow_right (by decide : 0<2) l
  change 256*25+131372+30<256*(2^i*3)
  omega

theorem short (i : Fin 8) (l : 2≤i.val) :
    Pin.shut+Pin.rate*2^(i.val+(Pin.tape i.val).length)+30<Pin.time true true i.val := by
  decide +revert +kernel

theorem payload (l : 2≤i) (v : k<(Pin.tape i).length) :
    Pin.shut+Pin.rate*2^(i+1+k)+30<Pin.time true true i := by
  by_cases h : 8≤i
  · have e : board.clock.E+Pin.elapsed true true i=age i (Pin.tape i) :=
      Pin.date _ _ (Pin.forever _)
    exact board.fits (fast h) e (by omega)
  have g : Pin.shut+Pin.rate*2^(i+(Pin.tape i).length)+30<Pin.time true true i :=
    short ⟨i,by omega⟩ l
  have u := Nat.mul_le_mul_left Pin.rate (Nat.pow_le_pow_right
    (by decide : 0<2) (show i+1+k≤i+(Pin.tape i).length by omega))
  omega

theorem allOutside (l : 2≤i) (v : k<(Pin.tape i).length) :
    Pin.edge<Pin.site i k := board.outside (i+1+k) _ (payload l v)

theorem allSilent (l : 2≤i) (v : k<(Pin.tape i).length) (t : Nat) :
    ¬Watched.alarm.fires (Pin.changed i k t) := by
  have e := payload l v
  exact Pin.lateEdit (t:=Pin.time true true i) (by omega) (allOutside l v) t

theorem allAtOnce (l : 2≤i)
    (f : ∀ j≤Pin.edge,y j=run (Pin.row true true) (Pin.time true true i) j) (n : Nat) :
    ¬Watched.alarm.fires (run y n) := by
  have p : 0<(Pin.tape i).length := List.length_pos_iff.mpr (Seam.live Pin.grows _)
  have e := payload l p
  exact Pin.immune (by omega) f n

theorem endTap (l : 8≤i) : Pin.edge<Pin.site i (Pin.tape i).length := by
  have e : board.clock.E+Pin.elapsed true true i=age i (Pin.tape i) :=
    Pin.date _ _ (Pin.forever _)
  exact board.taps (fast l) e (Nat.le_refl _)

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
