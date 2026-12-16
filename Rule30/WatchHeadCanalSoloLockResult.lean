import Rule30.WatchHeadCanalSoloLockBridge

/-! A quiet trial is unique in spacetime. A port with a
low input and a port with a high input cannot coexist on one orbit.
These statements require the full western half-line in Gate.Ready. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

variable {x : Row} {t : Nat} {j : Int}

theorem noHit (h : Gate.Ready (run x t) j true) (s : Nat) (i : Int) :
    ¬Welcome.Hit (run x s) i := by
  intro z
  have f := z.repeat t
  rw [←run_add,show s+65*t=t+(s+65*t-t) by omega,run_add] at f
  exact noPacket h _ _ f

theorem noAdmit (h : Gate.Ready (run x t) j true) (s : Nat) (i : Int) :
    ¬Welcome.Admit x i s := fun z => noHit h _ _ z.hit

theorem noWestEver (h : Gate.Ready (run x t) j true) (s : Nat) (i : Int) :
    ¬Present (run x s) i false := by
  intro z
  have f := Welcome.strip z
  rw [←run_add] at f
  exact noHit h _ _ f

theorem noLow (h : Gate.Ready (run x t) j true) (s : Nat) (i : Int) :
    ¬Gate.Ready (run x s) i false := by
  intro z
  have f := z.launch
  rw [←run_add] at f
  exact noWestEver h _ _ f

private theorem order {s : Nat} {i : Int} (h : Gate.Ready (run x t) j true)
    (g : Gate.Ready (run x s) i true) : s≤t := by
  apply Nat.le_of_not_lt
  intro e
  have p := noRetry h (t:=s-t) (by omega) i true
  rw [←run_add,Nat.add_sub_of_le (by omega)] at p
  exact p g

theorem unique (h : Gate.Ready (run x t) j true) (s : Nat) (i : Int) (b : Bool) :
    Gate.Ready (run x s) i b ↔ s=t ∧ i=j ∧ b=true := by
  constructor
  · intro g
    cases b
    · exact False.elim (noLow h _ _ g)
    have e := Nat.le_antisymm (order h g) (order g h)
    rw [e] at g
    have a := same (prepared g) (prepared h)
    exact ⟨e,by omega,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact h

theorem two {s : Nat} {i : Int} {a b : Bool}
    (h : Gate.Ready (run x t) j a) (g : Gate.Ready (run x s) i b)
    (d : t≠s ∨ j≠i) : a=false ∧ b=false := by
  cases a
  · cases b
    · exact ⟨rfl,rfl⟩
    exact False.elim (noLow g t j h)
  have u := (unique h s i b).mp g
  omega

theorem staged (y : Row) (t n : Nat) :
    let x := Gate.stage t n y
    let j := Gate.port t n
    (∃s i,Gate.Ready (run x s) i false) ↔ run y t j=false := by
  intro x j
  have w : Gate.Ready (run x t) j (run y t j) := Gate.ready ..
  cases e : run y t j
  · rw [e] at w
    exact iff_of_true ⟨t,j,w⟩ rfl
  rw [e] at w
  exact iff_of_false (fun ⟨s,i,g⟩ => noLow w s i g) (by decide)

/-- A finite retry corridor aligned to the same physical plate.
Even its very first mismatch is enough to force an earlier western
disruption, without checking the rest of the pad. -/
theorem Bridge.westFirst {s : Int} (h : Bridge x s j)
    {i : Int} (l : s≤i)
    (w : ∀k,s≤k → k<i → run x t k=Steer.wall (referenceAt j t) k)
    (e : run x t i≠Steer.wall (referenceAt j t) i)
    (a : (i-referenceAt j t)%137=71 ∨ (0<t ∧ (i-referenceAt j t)%137=126)) :
    ∃r<t,run x r (s-1)≠Steer.wall (referenceAt j r) (s-1) := by
  apply Classical.byContradiction
  intro z
  have p : clocked x s j t := by
    intro r u
    exact Classical.byContradiction (fun f => z ⟨r,u,f⟩)
  have d := h.excludes p i l w e
  exact a.elim d.1 (fun v => d.2 v.1 v.2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
