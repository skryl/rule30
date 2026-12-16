import Rule30.TrackBeaconEcho

/-! Tests captured by the echo law. A spatially unanchored test can
inspect any fixed finite number of consecutive rows. A test running
on fixed moving sites can inspect an infinite future. Neither is
allowed an externally authenticated starting tick. -/
namespace Rule30.TrackBeacon
open Ruler (frame)
set_option Elab.async false

def Invariant (A : Row → Prop) := ∀{x y},Echo x y → A y → A x

def East (A : Row → Prop) :=
  ∀x,A x → ∃b,∀y,(∀i≥b,y i=x i) → A y

def Later (A : Row → Prop) (x : Row) := ∃t,A (frame x t)

def Anywhere {n : Nat} (test : (Fin n → Nat → Bool) → Prop) (x : Row) :=
  ∃ (t : Nat) (i : Int),test (fun j r => run x (t+j.val) (i+↑r))

def Rays (b : Int) (test : (Nat → Nat → Bool) → Prop) (x : Row) :=
  test (fun (t j : Nat) => frame x t (b+↑j))

variable {x y : Row} {A : Row → Prop}

theorem Echo.unbounded (e : Echo x y) (a : East A) (h : A y) (T : Nat) :
    ∃D,T<D ∧ A (frame x D) := by
  obtain ⟨b,u⟩ := a y h
  obtain ⟨D,l,f⟩ := e b T
  refine ⟨D,l,u _ ?_⟩
  intro i hi
  have g := f 0 i hi
  rwa [Nat.add_zero,Ruler.origin] at g

theorem Echo.reset (e : Echo x y) (a : East A) (h : Later A y) (T : Nat) :
    ∃D,T<D ∧ A (frame x D) := by
  obtain ⟨t,g⟩ := h
  obtain ⟨b,u⟩ := a _ g
  obtain ⟨D,l,f⟩ := e b T
  exact ⟨D+t,by omega,u _ (f t)⟩

theorem East.invariant (a : East A) : Invariant (Later A) := by
  intro x y e h
  obtain ⟨t,_,g⟩ := e.reset a h 0
  exact ⟨t,g⟩

theorem rays (b : Int) (test : (Nat → Nat → Bool) → Prop) : East (Rays b test) := by
  intro x h
  refine ⟨b,?_⟩
  intro y a
  rw [Rays,show (fun (t j : Nat) => frame y t (b+↑j))=(fun (t j : Nat) => frame x t (b+↑j)) by
    funext t j;exact Ruler.same a t _ (by omega)]
  exact h

theorem Echo.copy {n : Nat} (e : Echo x y) (t : Nat) (i : Int) (T : Nat) :
    ∃D,T<D ∧ ∀(j : Fin n) (r : Nat),run x (D+t+j.val) (i+↑D+↑r)=run y (t+j.val) (i+↑r) := by
  obtain ⟨D,d,h⟩ := e.physical (i-↑t-↑n) T
  refine ⟨D,d,?_⟩
  intro j r
  rw [Nat.add_assoc,show i+↑D+↑r=i+↑r+↑D by omega]
  exact h _ _ (by omega)

theorem anywhere {n : Nat} (test : (Fin n → Nat → Bool) → Prop) :
    Invariant (Anywhere test) := by
  rintro x y e ⟨t,i,h⟩
  obtain ⟨D,_,g⟩ := e.copy (n:=n) t i 0
  refine ⟨D+t,i+↑D,?_⟩
  rw [funext (fun j => funext (g j))]
  exact h

theorem Invariant.same (a : Invariant A) (g : Echo x y) (h : Echo y x) :
    A x ↔ A y := ⟨a h,a g⟩

theorem Invariant.queue (a : Invariant A) (p : CTS.Program) (u v : List Bool) :
    A ((Rotor.Front.Pair.Compass.Queue.code p).row u) ↔
    A ((Rotor.Front.Pair.Compass.Queue.code p).row v) :=
  a.same (original p u v) (original p v u)

end Rule30.TrackBeacon
