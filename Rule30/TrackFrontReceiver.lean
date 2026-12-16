import Rule30.TrackFrontCrossing

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A fixed eleven-tick period check is an exact passive
receiver for entry into the committed class anywhere on the
first-disagreement path. -/

open QueueVeto.FuseTrack.History (field)

def Fired (x : Row) (q : Int) :=
  ∃t b,Spot (run x t) (q+39*↑t) b ∧ 16≤mark (run x t) (q+39*↑t) b

def Reports (x : Row) (i : Int) := ∃t,run x (t+11) i≠run x t i

variable {x : Row} {q a i : Int}

theorem waiting (h : Spot x q a) (l : i+14≤a) (n : ¬Fired x q) (t : Nat) :
    run x t i=bit (q+39*↑t+i) := by
  obtain ⟨b,g,w⟩ := walk h t
  have e : mark (run x t) (q+39*↑t) b<16 :=
    Int.lt_of_not_ge fun r => n ⟨t,b,g,r⟩
  have u := w.1 e
  have h₁ := range h
  have h₂ := range g
  exact field g.1 i (by omega)

theorem sound (h : Spot x q a) (l : i+14≤a) (r : Reports x i) : Fired x q := by
  obtain ⟨t,f⟩ := r
  apply Classical.byContradiction
  intro n
  apply f
  rw [waiting h l n,waiting h l n]
  exact same (by omega)

theorem quiet (h : Spot x q a) (l : i+14≤a) (n : ¬Reports x i) (t : Nat) :
    run x t i=bit (q+39*↑t+i) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases y : t<11
    · rw [h.1.below _ _ (by omega)]
      congr 1
      omega
    let s := t-11
    have e : run x (s+11) i=run x s i :=
      Classical.byContradiction fun g => n ⟨s,g⟩
    rw [show s+11=t by unfold s;omega] at e
    rw [e,ih s (by unfold s;omega)]
    exact same (by unfold s;omega)

theorem receiver (h : Spot x q a) (l : i+14≤a) : Reports x i ↔ Fired x q := by
  refine ⟨sound h l,?_⟩
  rintro ⟨t,b,g,u⟩
  obtain ⟨c,z,_,v⟩ := irrevocable g u (2*(b-i)+15).toNat
  rw [←run_add,show q+39*↑t+39*↑(2*(b-i)+15).toNat=
    q+39*↑(t+(2*(b-i)+15).toNat) by omega] at z
  obtain ⟨s,_,p⟩ := across h (show i≤a by omega) z (by omega)
  exact Classical.byContradiction fun n => p.2 (quiet h l n s)

end Rule30.TrackFront
