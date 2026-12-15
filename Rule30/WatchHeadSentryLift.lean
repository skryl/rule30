import Rule30.WatchHeadSentryTable

/-! The checked transition survives arbitrary higher bits of the growing word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

theorem coherent {x y : Nat} (e : x%2^36=y%2^36) (b : Bool) (t : Nat) :
    accepts b t x ↔ accepts b t y := by
  unfold accepts ready valid
  rw [show x%2^28=y%2^28 by omega,
    show x/2^28%16=y/2^28%16 by omega,show x/2^28%256=y/2^28%256 by omega]

theorem initialized {y : Nat} (h : valid y) : accepts (active y) 0 (pack y) := by
  have v : valid (y%256) := by rw [valid,show y%256%16=y%16 by omega];exact h
  have e : active (y%256)=active y := by simp only [active,show y%256%128=y%128 by omega,Nat.mod_mod]
  have p := enter ⟨_,by omega⟩ v
  rw [coherent (y:=pack (y%256)) (by unfold pack core;omega),←e]
  exact p

theorem close {b : Bool} {t x : Nat} (h : t<20) (a : accepts b t x) :
    (clock t=false → x.testBit 0=false) ∧
    signal x=decide (b=true ∧ t=19) ∧
    early x=decide (b=true ∧ t=14) ∧
    ((b=true ∧ t=19) ∨ accepts b (t+1) (Watched.tick (clock t) x)) := by
  rw [accepts,if_neg (by omega)] at a
  have z := check b ⟨t,h⟩ (x/2^28%256) (List.contains_iff_mem.mp a.2)
  change claim b t ((table b t).1+2^28*(x/2^28%256)) at z
  have v : x%2^36=(table b t).1+2^28*(x/2^28%256) := by rw [←a.1];omega
  rw [←v] at z
  obtain ⟨c,d,e,f⟩ := z
  have g := Watched.initial x 36
  refine ⟨fun q => (g 0 (by decide)).trans (c q),?_,?_,?_⟩
  · rw [signal,g 24 (by decide),g 25 (by decide),g 26 (by decide),g 27 (by decide)]
    exact d
  · rw [early,g 24 (by decide),g 25 (by decide),g 26 (by decide),g 27 (by decide)]
    exact e
  have u := (Watched.initial x 37).tick (n:=36) (clock t)
  rw [coherent u.clip,show x%2^37=x%2^36+2^36*(x/2^36%2) by omega]
  exact f ⟨_,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
