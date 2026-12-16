import Rule30.TideWatchSource

/-! The three contact bits are genuine generated highs. Replacing
just one removes every possible high-head parse on that command row.
A failed parse need not be a valid alternative configuration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}

def ray : Nat → Nat
  | 0 => 28
  | 1 => 27
  | 2 => 25
  | _ => 24

def visit : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 27
  | _ => 63

def siteAt (k : Nat) : Int := 6+↑(ray k)+↑(visit k)

theorem taps (i : Fin 4) :
    (clock true).tap (i.val+1)=6+↑(ray i.val) := by
  exact (clock true).locate ((top true).higher (ray i.val)) _
    (by change _ = _
        rw [show (clock true).P=1 by rfl]
        exact (show ∀j : Fin 4,
          Watched.Control.Motion.Vault.Ray.walk (seed true >>> ray j.val) (1*2^(j.val+1))=
            (seed true >>> ray j.val) ^^^ 1 by decide +kernel) i)

theorem atTime (i : Fin 4) : Repeat.date true i.val=visit i.val := by
  rw [Repeat.scale]
  exact (show ∀j : Fin 4,2^j.val*9-9=visit j.val by decide) i

theorem signal (i : Fin 4) : run (row true) (visit i.val) (siteAt i.val)=decide (i.val≠0) := by
  have g := (top true).run (visit i.val) (ray i.val)
  have q : ∀j : Fin 4,(Watched.Control.Motion.Vault.Ray.walk (seed true)
      (visit j.val)).testBit (ray j.val)=decide (j.val≠0) := by decide +kernel
  exact g.trans (q i)

theorem generated (i : Fin 4) (e : i.val≠0) :
    Repeat.tape true i.val=CTS.initial Repeat.loop [true] ∧
    Binary.parse (clock true) 1 ((clock true).row (visit i.val)) i.val [true]=true ∧
    run (row true) (visit i.val) (siteAt i.val)=true := by
  have g := (commands true i.val (Repeat.ongoing _)).2.1
  rw [atTime,Repeat.marked] at g
  exact ⟨Repeat.grows _,g,(signal i).trans (decide_eq_true e)⟩

def changed (k : Nat) : Row := fun i =>
  if i=6+↑(ray k) then !((clock true).row (visit k) i) else (clock true).row (visit k) i

theorem noHigh (i : Fin 4) (k : Nat) (w : Word) :
    ¬Binary.parse (clock true) 1 (changed i.val) k (true::w)=true := by
  have h := (Binary.reaches (p:=Repeat.loop) (w:=[true]) (c:=clock true)
    rfl (Repeat.ongoing i.val)).2.1
  change (clock true).E+Repeat.date true i.val=age i.val (Repeat.tape true i.val).tape at h
  rw [atTime,Repeat.marked] at h
  apply Binary.noHead h
  rw [taps]
  constructor
  · rw [changed,if_pos rfl]
    exact fun a => (Bool.not_eq_self _).mp a
  intro j l
  rw [changed,if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
