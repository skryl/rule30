import Rule30.WatchHeadSieveTable

/-! Five bits suffice for the clock invariant. The physical data above them remain unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

theorem enters (z : Nat) (a : allowed z) : field 0 (seed z) := by
  have h : (profile 0).1<2^26 := by decide
  rw [field,seed,show ((profile 0).1+2^26*z)%2^26=(profile 0).1 by omega,
    show ((profile 0).1+2^26*z)/2^26=z by omega]
  exact ⟨rfl,a⟩

theorem leaves {x : Nat} (h : field 20 x) :
    allowed (x >>> 26) ∧ x=seed (x >>> 26) := by
  change field 0 x at h
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨h.2,by rw [seed,←h.1,Nat.mod_add_div]⟩

theorem consistent {x y t : Nat} (h : Watched.Match x y 31) :
    detected x=detected y ∧ (field t x ↔ field t y) := by
  have a := h.clip
  constructor
  · rw [detected,detected,h 21 (by decide),h 22 (by decide),h 23 (by decide),
      h 24 (by decide),h 25 (by decide)]
  rw [field,field,show x%2^26=y%2^26 by omega,show x/2^26%32=y/2^26%32 by omega]

theorem follows {t x : Nat} (e : t<20) (h : field t x) :
    (clock t=false → x.testBit 0=false) ∧
    x.testBit 25=pulse t ∧ detected x=false ∧
    (if trip t x then detected (Watched.tick (clock t) x)=true
     else field (t+1) (Watched.tick (clock t) x)) := by
  have z := check ⟨t,e⟩ ⟨x/2^26%32,by omega⟩ h.2
  change transition t ((profile t).1+2^26*(x/2^26%32)) at z
  rw [←h.1,show x%2^26+2^26*(x/2^26%32)=x%2^31 by omega] at z
  obtain ⟨a,b,c,d⟩ := z
  have g := Watched.initial x 31
  refine ⟨fun p => (g 0 (by decide)).trans (a p),(g 25 (by decide)).trans b,
    (consistent (t:=t) g).1.trans c,?_⟩
  have m := (Watched.initial x 32).tick (n:=31) (clock t)
  have u := consistent (t:=t+1) m
  have eq : trip t x ↔ trip t (x%2^31) := by rw [trip,trip,g 26 (by decide)]
  have w := d ⟨x/2^31%2,by omega⟩
  dsimp only at w
  rw [show x%2^31+2^31*(x/2^31%2)=x%2^32 by omega] at w
  by_cases a : trip t x
  · rw [if_pos a,u.1]
    rw [if_pos (eq.mp a)] at w
    exact w
  rw [if_neg a,u.2]
  rw [if_neg (mt eq.mpr a)] at w
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
