import Rule30.CompassBellCrestSelectorCarryTape

namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

theorem sleeping : ∀ a s : Bool,
    (Next.layer a (!a) false true (17*s.toNat+44)).testBit 0=false := by
  decide +kernel

theorem cold (a : Bool) (w : List Bool) (p : Tape) :
    result (board false a (!a) false true p w) w 0=false := by
  have z : Waiting (Next.board false a (!a) false true w) 0 (phase w.length)
      (arrival w+44) := by
    intro t _
    have f := Difference.bottom (darkLine a (!a) w t) (darkPair a (!a) w t)
    have := offsetLine w
    rw [joinPoint,clock,show (t+Pace.offset (line w))%17=(phase w.length+t)%17 by omega] at f
    intro i hi
    rw [Next.frozen _ _ _ _ _ _ _ _ (by omega)]
    exact f i hi
  have q := Next.persisted (Next.lower _ _ _ _ _ _) z 0 (by decide)
  rw [←Nat.add_assoc,Next.layer,←Nat.mod_add_mod,chooser] at q
  rw [encoded,sight,(upper _ _).later _ _ (by unfold ray;omega)]
  exact q.trans (sleeping a (pick w))

theorem hot (a : Bool) (w : List Bool) (p : Tape) :
    result (board true a (!a) false true p w) w 0=(a ^^ pick w) := by
  rw [start]
  cases a <;> cases pick w <;> rfl

def purpose (on a : Bool) (w : List Bool) := Next.board on a (!a) false true w

end Rule30.HiddenTile.Selector.Cascade
