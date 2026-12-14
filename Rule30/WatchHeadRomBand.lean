import Rule30.WatchHeadRomReader
import Rule30.CompassQueueMarked

/-!
A return to a physical band can be read starting from any
phase. Even its scale does not need to be aligned to the
initial word. Tests use only the lower part of the actual row.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass
open HeadPilot (q)

theorem tick (d : Deck) (s t : Nat) : q.after (live d s) t=live d (s+t) := advance d s t

theorem same (d : Deck) (s u k : Nat) :
    q.matchesAt (live d s) (live d u) k=q.matchesAt (q.stream s) (q.stream u) k := by
  rw [Bool.eq_iff_iff,q.band,q.band]
  constructor <;> intro h i lo hi
  · rw [←stream d s i hi,←stream d u i hi];exact h _ lo hi
  rw [stream _ _ _ hi,stream _ _ _ hi];exact h _ lo hi

theorem clear (d : Deck) (s k : Nat) : q.clear k (live d s)=true ↔ 2^k ∣ s := by
  rw [←q.reset,Queue.Panel.clear,Queue.Panel.clear,q.band,q.band]
  constructor <;> intro h i lo hi
  · rw [←stream d s i hi];exact h _ lo hi
  rw [stream _ _ _ hi];exact h _ lo hi

theorem touch (d : Deck) (j : Nat) (w : Pulse.Word) : q.touch (row d j w) (5*j) := by
  have a : q.tap (5*j)≤q.source := by have := q.geometry (5*j);omega
  rw [row,Queue.Panel.touch,clear,stream _ _ _ a,launch,scale]
  refine ⟨Nat.dvd_mul_right ..,?_⟩
  rw [q.active]
  have := (bounds w).2.1
  exact decide_eq_true (by omega)

theorem clearance (d : Deck) {s t j : Nat} (a : 0<t) (b : t≤scale j)
    (h : scale j ∣ s+t) : q.First (live d s) (q.clear (5*j)) t := by
  refine ⟨a,?_,?_⟩
  · rw [tick,clear]
    exact h
  intro u _ hi
  rw [tick,Bool.eq_false_iff,Ne,clear]
  intro g
  have f : scale j ∣ t-u := by
    rw [show t-u=s+t-(s+u) by omega]
    exact Nat.dvd_sub h g
  have := Nat.le_of_dvd (by omega : 0<t-u) f
  omega

def Turn (j : Nat) (x : Row) (t : Nat) : Prop :=
  q.First x (fun y => q.matchesAt y x (5*j)) t

def Cycles (j : Nat) : Nat → Row → Nat → Prop
  | 0, _, t => t=0
  | n+1, x, t => ∃ a b,Turn j x a ∧ t=a+b ∧ Cycles j n (q.after x a) b

theorem interval (d : Deck) (j s : Nat) : Turn j (live d s) (scale j) := by
  refine ⟨positive _,?_,?_⟩
  · dsimp only
    rw [tick,same,q.period]
    exact Nat.dvd_refl _
  intro u a b
  dsimp only
  rw [tick,same,Bool.eq_false_iff,Ne,q.period]
  exact fun e => Nat.not_le_of_lt b (Nat.le_of_dvd a e)

theorem cycles (d : Deck) (j n s t : Nat) :
    Cycles j n (live d s) t ↔ t=scale j*n := by
  induction n generalizing s t with
  | zero => simp [Cycles]
  | succ n ih =>
    rw [Cycles,Nat.mul_succ]
    constructor
    · rintro ⟨a,b,h,rfl,g⟩
      have e := q.firstUnique h (interval d j s)
      rw [tick,ih] at g
      rw [g,e,Nat.add_comm]
    intro h
    refine ⟨scale j,scale j*n,interval d j s,by omega,?_⟩
    rw [tick,ih]

theorem retained {j n t : Nat} {x : Row} (e : Cycles j n x t) :
    q.matchesAt (q.after x t) x (5*j)=true := by
  induction n generalizing t x with
  | zero =>
    rw [Cycles] at e
    rw [e,q.origin,q.band]
    exact fun _ _ _ => rfl
  | succ n ih =>
    obtain ⟨a,b,p,rfl,v⟩ := e
    rw [q.plus,q.band]
    intro i lo hi
    exact ((q.band ..).mp (ih v) i lo hi).trans ((q.band ..).mp p.2.1 i lo hi)

end Rule30.HeadRom
