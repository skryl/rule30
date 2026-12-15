import Rule30.HiddenTileCedarReplay
import Rule30.TwoFiveGuardedDelay
import Rule30.TwoFiveGuardedReturn

/-! The Cedar output and two fresh lower pairs create the guarded
input of the eastbound gate. The known high neighbor works for
both polarities and puts no condition on the surrounding row. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Routing.Op (LeftEq Pins)
open Pine (Below put)
open Fir (view)

def mount (y : Row) := put (-8688) true (put (-8689) false (view y 8690))
def prepare (y : Row) := Cedar.prepare 0 false (mount y)
def arrive (x : Row) := view (run x 8635) (-8689)
def tape (x : Row) := view (arrive x) 709
def east (x : Row) := view (run x 12960) (-8690)

variable {x y : Row} {k : Nat} {s : Bool}

theorem pins (h : Pins x k y) : Pins (prepare x) (21650+k) (prepare y) := by
  intro i l _
  apply Cedar.prepSame
  intro u a _
  apply Pine.Stream.putSame
  intro v b _
  apply Pine.Stream.putSame
  intro w c d
  exact h (8690+w) (by omega) (by omega)

theorem guard (h : Below x (-8688) (mount y)) (e : x (-8688)=s) :
    let z := view (run x 2) (-8690)
    LeftEq z y ∧ z 0=(!s) ∧ z 1=true := by
  rw [mount] at h
  have p : Pine.Band x (-8688) (1,s.toNat) := by
    intro i hi
    change i<1 at hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,e]
    cases s <;> decide
  have b := h.restore.grow (h.grow p)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [view,run,run,run,h.restore.restore _ (by omega),view,
      show 8690+(-8690+i)=i by omega]
  · have u := h.restore.emit (h.emit e)
    change step (step x) (-8688-1-1)=(!s)
    rw [u]
    cases s <;> rfl
  have v := b 1 (by cases s <;> decide)
  exact v.trans (by cases s <;> decide)

theorem ready (g : LeftEq x (prepare y)) :
    Cedar.Ready (arrive x) (x 0) (view (mount y) (-8689)) := by
  have h : Cedar.Entry x 0 (x 0) false (mount y) := ⟨rfl,g⟩
  have e := h.ready
  rw [Bool.xor_false] at e
  exact e

theorem output (g : LeftEq x (prepare y)) :
    LeftEq (east x) y ∧ east x 0=(!x 0) ∧ east x 1=true := by
  have h : Cedar.Entry x 0 (x 0) false (mount y) := ⟨rfl,g⟩
  have u := h.output
  rw [Bool.xor_false] at u
  rw [east,show (12960:Nat)=12958+2 from rfl,run_add]
  exact guard u.2 u.1

def wing : Guarded.Tile where
  ticks := 12960
  cells := 21650
  pos := by decide
  act := Bool.not
  make := prepare
  Observed x := Spruce.Window (tape x) (x 0)
  preserve := pins
  send := by
    intro x y h _
    have eq : Guarded.after x 12960 21650=east x := by
      funext i
      rw [Guarded.after,Rotor.Front.shift,Ruler.frame,east,view]
      congr 1;omega
    dsimp only
    unfold Guarded.after at eq
    rw [eq]
    exact ⟨(ready h).window,output h⟩

end Rule30.HiddenTile.Ash
