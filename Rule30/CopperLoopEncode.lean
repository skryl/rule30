import Rule30.CopperLoopAlarm

/-! The finite initialization rule exposes two independent parameters,
the common preparation and one binary switch. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)

def edge (q : Setup) := west q-41*9
def width (q : Setup) := (roof q-edge q).toNat

def prepare (f : Word → Setup) (g : Word → Bool) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := edge (f w)+1
  data w := List.ofFn fun i : Fin (width (f w)) =>
    start (f w) (g w) (edge (f w)+1+↑i.val)

theorem phaseZero (q : Setup) (b : Bool) : Lower (start q b) (edge q) 0 :=
  (Coupler.downstream (left q b) 9).phase (by decide)

theorem assembled (f : Word → Setup) (g : Word → Bool) (w : Word) :
    (prepare f g).row w=start (f w) (g w) := by
  funext i
  rw [Encoding.row]
  dsimp only [prepare]
  by_cases h : i≤edge (f w)
  · rw [if_pos (by omega),wall_read]
    have z := phaseZero (f w) (g w) (edge (f w)+1-i-1).toNat
    rw [show edge (f w)-↑(edge (f w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show edge (f w)+1+↑(i-(edge (f w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [support (f w) (g w) i (by omega)]
  simp [Period.read]

theorem switched {f : Word → Setup} {g : Word → Bool} {u v : Word}
    (e : f u=f v) (a : g u=false) (d : g v=true) (i : Int) :
    (prepare f g).row u i=((prepare f g).row v i ^^ decide (i=ray (f u))) := by
  rw [assembled,assembled,a,d,e,oneCell]

end Rule30.Copper.Loop
