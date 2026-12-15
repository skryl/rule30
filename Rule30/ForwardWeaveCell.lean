import Rule30.ForwardWeaveRelay

/-!
A message visits live cells along a westbound pulse. At every occupied
distance inspect the storage bit written by that pulse. In ordinary
Rule 30 it is one on the interior, zero precisely at the collision.
This removes any need to localize the alarm to a designated tap.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

open ForwardWave (period first enabled)
open Ruler (frame)
open Queue (panel code)

def date (p : Program) (s i : Nat) := period p*s+(i+1)/2

def site (p : Program) (s i : Nat) : Int := -2-↑i+↑(date p s i)

def cell (p : Program) (w : Word) (s i : Nat) :=
  run ((code p).row w) (date p s i) (site p s i)

theorem delay (p : Program) (s i : Nat) :
    let b := period p*s
    (date p s i=ForwardWave.tick b i ∧ site p s i=ForwardWave.site b i) ∨
    (date p s i=ForwardWave.tick b i+1 ∧ site p s i=ForwardWave.site b i+1) := by
  simp only [site,date,ForwardWave.site,ForwardWave.tick]
  omega

variable {p : Program} {w : Word} {s i j k n : Nat}

theorem written (u : enabled (flags p w s) (first p) i=true) :
    cell p w s i=(!flags p w s i) := by
  obtain ⟨k,g⟩ := ForwardWave.level w s
  have z := ForwardWave.collision (p:=p) g
  obtain ⟨a,b⟩ := (ForwardWave.enabled_iff ..).mp u
  have l := (z.bound (ForwardWave.reaches p _)).mp b
  have o : 0<first p := ((panel p).geometry 0).1
  have y : 0<i := by omega
  obtain ⟨m,e⟩ := g
  have f := ((panel p).reset _ k).mpr (Nat.dvd_mul_right (2^k) (2*m+1))
  obtain ⟨v,d⟩ := ((panel p).blank ..).mp f
  have c : HeadContact.Clear ((panel p).stream (2^k*(2*m+1))) (-2) i := by
    apply HeadContact.Clear.short (k:=station p k) _ l
    change HeadContact.Clear _ (panel p).source ((panel p).distance k)
    rw [HeadContact.Clear,((panel p).geometry k).2.1]
    exact d
  change ForwardWave.write ((code p).row w) (period p*s) i=_
  rw [ForwardWave.write,Ruler.add,flags,ForwardWave.strip,ForwardWave.emitted,e,
    c.read v y]
  exact c.complement v y

theorem reached (h : arrive p w j s) (u : first p≤i) (v : i≤station p j) :
    enabled (flags p w s) (first p) i=true :=
  (ForwardWave.enabled_iff ..).mpr ⟨u,fun l x y => h l x (by omega)⟩

theorem dark (h : arrive p w j s) (u : first p≤i) (v : i≤station p j) (z : cell p w s i=false) :
    i=station p j ∧ flags p w s (station p j)=true := by
  rw [written (reached h u v),Bool.not_eq_false'] at z
  by_cases t : i<station p j
  · have := h i u t;rw [z] at this;contradiction
  obtain rfl := (show i=station p j by omega)
  exact ⟨rfl,z⟩

end Rule30.ForwardWeave
