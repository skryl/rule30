import Rule30.PentaNeedleTaps
import Rule30.CouplerWicketVeto

/-! Command 0 generates a pair. Reading its first value selects
the extent of the second read. The machine after either or both
edits still has the original program. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def program (a b : Bool) : CTS.Program where
  size := 5
  positive := by decide
  rules j := match j.val with
    | 0 => [a,b]
    | 3 => [false,false,true]
    | _ => [true]

def initial (a b : Bool) := CTS.initial (program a b) [true]
def tape (a b : Bool) := line (program a b) [true]
def child (a b p q : Bool) : CTS.Config (program a b) := ⟨⟨1,by change 1<5;decide⟩,[p,q]⟩
def second (a b p q : Bool) : CTS.Config (program a b) :=
  ⟨⟨2,by change 2<5;decide⟩,q::(if p then [true] else [])⟩
def orbit (a b p q : Bool) := iterateSource CTS.next (second a b p q)
def answer (p q : Bool) := !(p || q)

variable (a b p q : Bool)

theorem generation :
    CTS.next (initial a b)=child a b a b ∧ CTS.next (child a b p q)=second a b p q ∧
    tape a b 1=[a,b] ∧ tape a b 2=b::(if a then [true] else []) :=
  by cases p <;> cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem cycle (h : answer p q=false) (n : Nat) :
    orbit a b p q (n+6)=orbit a b p q (n+1) := by
  cases a <;> cases b <;> cases p <;> cases q <;> first | rfl | contradiction

theorem remains (h : answer p q=false) (n : Nat) : (orbit a b p q n).tape≠[] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n<6
    · exact (by decide +kernel : ∀a b p q,answer p q=false → ∀j : Fin 6,
        (orbit a b p q j.val).tape≠[]) a b p q h ⟨n,z⟩
    rw [show n=n-6+6 by omega,cycle a b p q h]
    exact ih _ (by omega)

theorem continuation : Halts CTS.next CTS.halted (second a b p q) ↔ answer p q=true := by
  constructor
  · rintro ⟨n,v⟩
    cases h : answer p q
    · exact False.elim (remains a b p q h n v)
    rfl
  intro h
  cases p <;> cases q <;> first | exact ⟨1,rfl⟩ | contradiction

theorem halts : Halts CTS.next CTS.halted (initial a b) ↔ answer a b=true := by
  rw [←continuation a b a b]
  obtain ⟨h,g,_⟩ := generation a b a b
  constructor
  · rintro ⟨n,v⟩
    rcases n with _|_|n
    · contradiction
    · rw [iterateSource,h] at v
      contradiction
    rw [iterateSource,h,iterateSource,g] at v
    exact ⟨n,v⟩
  rintro ⟨n,v⟩
  exact ⟨n+2,by rw [iterateSource,h,iterateSource,g];exact v⟩

end Rule30.QueueVeto.Race
