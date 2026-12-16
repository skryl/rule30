import Rule30.CopperFlagStart

/-! The same literal moving program is present in both initial rows. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
variable (q : Setup) (b : Bool)

theorem unitMultiple : 128∣entry q := by
  have v : 128∣span q :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) _
  have := phased q.k
  unfold entry;omega

theorem visible : Top (frame (start q b) (entry q)) (header q) raw := by
  intro i
  rw [frame,exposed _ _ _ (by rw [position];have := strict q;omega),medium,translated,
    header,show (12:Int)-↑(offset q.k)-↑(entry q)+↑i+↑(entry q)+↑(offset q.k)=12+↑i
      by omega,crown]

theorem literal : Top (start q b) (header q) raw := by
  have z : Edge.Finite (start q b) := ⟨_,support q b⟩
  let y := frame (start q b) (entry q)
  have u : Returns y (header q) 128 := topReturn (visible _ _)
  have e : Returns y (header q) (entry q) := by
    obtain ⟨j,g⟩ := unitMultiple q
    intro i l
    have v := u.repeatAt j 0 i l
    rw [Nat.add_zero,Ruler.origin,←g] at v
    exact v
  have h := Edge.previous (z.frame (entry q)) z e
  intro i
  rw [←h _ (by omega),visible]

theorem westOf : west q≤header q := by
  have l := strict q
  unfold west pin at *
  omega

def unit : Clock where
  x := start q b
  d := header q
  P := 128
  E := 0
  B j := Copper.locate (start q b) (header q) (west q) (128*2^j)
  H := topReturn (literal q b)
  L j := Copper.found (left q b) (westOf q) (dyad j)

end Rule30.Copper.Flag
