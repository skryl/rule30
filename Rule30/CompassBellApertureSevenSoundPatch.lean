import Rule30.CompassBellApertureSevenSoundChoose

/-! A finite data interval begins at one. The western medium has
period 533 and the eastern half-line above the interval is blank. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue
open Flare
open Tower.Sentry

structure Strip where
  x : Row
  width : Nat
  left : Canal.Lower x 0 0
  right : ∀ i : Int,↑width<i → x i=false

def Feed.strip (q : Feed) (r : Int) (a : Focus.origin q.ref r) : Strip where
  x := q.physical
  width := (r-q.shift).toNat
  left := q.back
  right := by
    intro i h
    have w : q.ref.tap q.k≤q.ref.d := by unfold Fast.Clock.tap;omega
    have v := a.1
    rw [q.above i (by unfold Feed.shift at h;omega)]
    exact Focus.blank q.ref r a _ _ (by omega)

def Choice.strip (c : Choice) (r : Int) (a : Focus.origin c.ref r) (e u : Nat) : Strip :=
  (c.mount e u).strip r a

def encode (f : List Bool → Strip) : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin (f w).width => (f w).x (1+↑i.val)

theorem encoded (f : List Bool → Strip) (w : List Bool) :
    (encode f).row w=(f w).x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  by_cases h : i<1
  · rw [if_pos h,Canal.wall_read]
    have g := (f w).left (1-i-1).toNat
    rwa [show (0:Int)-↑(1-i-1).toNat=i by omega,eq_comm] at g
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [(f w).right _ (by omega)]
  simp [Period.read]

theorem width (f : List Bool → Strip) (w : List Bool) :
    ((encode f).data w).length=(f w).width := List.length_ofFn

end Rule30.Watched.Control.Seven.Edge.Sound.Shell
