import Rule30.WatchHeadCanalDockSeedAperture

/-! The long command window spans both positive appends. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def pair := [true,false]
def live := sender pair

private theorem suffix {w : List Bool} {k z : Nat}
    (g : Ray.walk seed (age w) >>> k=z) {a : Int}
    (e : a+displacement w= -6479+↑k+↑(age w)) : Top (board w) a z := by
  have p := (top.run (age w)).higher k
  rw [g] at p
  intro i
  rw [board,slide,←p i,frame]
  congr 1
  omega

theorem full : Top (board pair) (-7090) z10 :=
  suffix (k:=79) (by decide +kernel) (by decide +kernel)

theorem installed (w : List Bool) : (sender w).x=board w := rfl

theorem row : live.x=board pair := installed pair

private theorem locate (j k : Nat) {d : Int} (a : -7090+↑k=d)
    (e : Ray.walk (z10>>>k) (2*2^j)=(z10>>>k) ^^^ 1) : live.tap j=d := by
  rw [←a]
  have p : Top live.x (-7090) z10 := by rw [row];exact full
  exact live.locate (p.higher k) j e

theorem pins : live.tap 1= -765 ∧ live.tap 4= -770 ∧ live.tap 7= -786 ∧ live.tap 10= -7090 :=
  ⟨locate 1 6325 (by decide) (by decide +kernel),locate 4 6320 (by decide) (by decide +kernel),
    locate 7 6304 (by decide) (by decide +kernel),locate 10 0 (by decide) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
