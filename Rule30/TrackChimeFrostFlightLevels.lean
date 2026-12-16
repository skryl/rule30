import Rule30.TrackChimeFrostFlightVisits

/-! Recover the next possible depth without a clock table. Observe
two consecutive flights crossing the current depth. Take the
shorter of their two breaking distances. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def climb (x : Row) (s u : Nat) :=
  ∃a b i j,flightTo x a (s+1) ∧ nextVisit x (s+1) a b ∧
    breaks x a i ∧ breaks x b j ∧ u=min i j

theorem minimum (w : Word) (r a b i j : Nat) (g : flightTo (seed w) a (depth r))
    (h : nextVisit (seed w) (depth r) a b) (f : breaks (seed w) a i) (z : breaks (seed w) b j) :
    min i j=depth r := by
  have m : depth r≤i := by
    obtain ⟨_,_,_,_,q⟩ := stamp w a
    rw [(q _).2.mp f];exact (q _).1.mp g
  have n : depth r≤j := by
    obtain ⟨_,_,_,_,q⟩ := stamp w b
    rw [(q _).2.mp z];exact (q _).1.mp h.2.1
  have e := uniqueVisit h (nextAt w r a g)
  obtain ⟨k,u⟩ := (through _ _ _).mp g
  by_cases l : k%2=1
  · rw [seed,moveBreak,u,failureAt _ _ _ l] at f
    omega
  rw [seed,moveBreak,e,←Nat.add_assoc,u,←Nat.mul_succ,
    failureAt r (k+1) j (by omega)] at z
  omega

theorem onward (w : Word) (a b r : Nat) :
    nextVisit (seed w) (depth r+1) a b ↔ nextVisit (seed w) (depth (r+1)) a b := by
  simp only [nextVisit,beyond]

theorem higher (w : Word) (r k : Nat) :
    climb (seed w) (depth r) k ↔ k=depth (r+1) := by
  constructor
  · rintro ⟨a,b,i,j,g,h,f,z,e⟩
    exact e.trans (minimum _ _ _ _ _ _ ((beyond _ _ _).mp g) ((onward _ _ _ _).mp h) f z)
  intro e
  let a := age w*2^(r+1)-age w
  have g : flightTo (seed w) a (depth (r+1)) := by
    rw [through]
    have l := Nat.le_mul_of_pos_right (age w) (Nat.two_pow_pos (r+1))
    rw [show age w+a=age w*2^(r+1) by unfold a;omega]
    exact Nat.dvd_mul_left _ _
  let b := a+2^(r+1)
  have h : nextVisit (seed w) (depth (r+1)) a b := nextAt _ _ _ g
  obtain ⟨i,_,_,_,u⟩ := stamp w a
  obtain ⟨j,_,_,_,v⟩ := stamp w b
  have f := (u _).2.mpr (rfl : depth i=depth i)
  have z := (v _).2.mpr (rfl : depth j=depth j)
  exact ⟨a,b,_,_,(beyond _ _ _).mpr g,(onward _ _ _ _).mpr h,f,z,
    e.trans (minimum _ _ _ _ _ _ g h f z).symm⟩

inductive up (x : Row) (s : Nat) : Nat → Nat → Prop
  | first : up x s 0 s
  | next {n j k} : up x s n j → climb x j k → up x s (n+1) k

theorem staircase (w : Word) (r n s : Nat) :
    up (seed w) (depth r) n s ↔ s=depth (r+n) := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h;cases h;rfl
    intro e;rw [e];exact .first
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | next g z => rw [(ih _).mp g] at z;exact (higher _ _ _).mp z
    intro e
    exact .next ((ih _).mpr rfl) ((higher _ _ _).mpr e)

theorem base : depth 0=0 :=
  ((failureAt 0 1 0 (by decide)).mp ⟨⟨fun u l e => by omega,fun h => by omega⟩,rfl⟩).symm

end Rule30.TrackChime.Frost.Flight
