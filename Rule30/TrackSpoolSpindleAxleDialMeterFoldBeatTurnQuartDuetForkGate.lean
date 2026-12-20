import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkInput

/-!
Five literal input bits write a sign at one site. This computation
and its repeated fan-out allow any initial row east of the nine
sites inspected here. Both alternatives use identical geometry.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open BlockCut (leftIter)
set_option maxRecDepth 5400
set_option maxHeartbeats 2300000

def gate (B G H D L : Bool) :=
  if G || H then !B else if L then B else !D && !B
def literals (B G H D L : Bool) :=
  129+4*B.toNat+8*G.toNat+16*H.toNat+32*D.toNat+64*L.toNat

theorem nor (D L : Bool) : gate false false false D L=(!(D || L)) := by
  revert D L;decide +kernel

theorem logic (B G H D : Bool) : gate B G H D true=(B ^^ (G || H)) := by
  revert B G H D;decide +kernel

variable {x : Row} {a : Int} (B G H D L : Bool)

theorem generated (e : Center.Edge x a) (p : BlockCut.Has x a 0 (literals B G H D L) 9) :
    Front (Rule30.run x 8) (a-8) (gate B G H D L) := by
  have g : ∀b j h d l,∀i:Fin 9,(leftIter (literals b j h d l) 8).testBit i.val=
      (0x13+256*(!(gate b j h d l)).toNat).testBit i.val := by decide +kernel
  refine ⟨e.after 8,?_⟩
  intro i u
  have q := ((p.later e 8) i u).trans (g B G H D L ⟨i,u⟩)
  simpa only [BlockCut.along,Nat.zero_add,Rule30.run,Int.natCast_zero,Int.sub_zero] using q

theorem circuit (e : Center.Edge x a) (p : BlockCut.Has x a 0 (literals B G H D L) 9) :
    Rule30.run x 8 a=(!(gate B G H D L)) ∧ ∀k,
    Output (Rule30.run x (date k)) (a-6-2*↑k) (rotate (gate B G H D L) k) := by
  have h := generated B G H D L e p
  refine ⟨by simpa only [Int.sub_add_cancel] using h.pin,?_⟩
  intro k
  have q := h.stream k
  rwa [←run_add,show 8+(6+2*k)=date k by unfold date;omega,
    show a-8+2=a-6 by omega] at q

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
