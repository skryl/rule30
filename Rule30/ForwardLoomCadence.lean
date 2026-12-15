import Rule30.ForwardLoomSparkSimulation

/-! A prefix with active writes in the same cyclic tag program.
Each block consumes four symbols and can append V at the last one.
The positions of the writes can vary independently of the suffix. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state)
open Spark.Source (V group cfg program atStep add join)

abbrev Flags := List (Bool × Bool × Bool)

def intro4 (p : Bool × Bool × Bool) : Word := [false,p.1,p.2.1,p.2.2]
def pad : Flags → Word
  | [] => []
  | p::s => intro4 p++pad s

def writes : Flags → Nat
  | [] => 0
  | p::s => p.2.2.toNat+writes s

def valid (n : Nat) (s : Flags) := s.length=2*(n+1) ∧ writes s=n+1
def span (n : Nat) := 8*(n+1)
def size (n : Nat) := 18*(n+1)
def index (n : Nat) := span n+Spark.Source.index n
def scale (N : Nat) := N/18-1

theorem recover (n : Nat) : scale (size n)=n := by unfold scale size;omega

theorem margin (n : Nat) : size n+8≤index n := by
  have h := Spark.Source.margin n
  unfold Spark.Source.size at h
  unfold size index span
  omega

theorem length (s : Flags) : (pad s).length=4*s.length := by
  induction s with
  | nil => rfl
  | cons p s h => simp [pad,intro4,h];omega

theorem width {n : Nat} {s : Flags} (h : valid n s) : (pad s).length=span n := by
  rw [length,h.1,span];omega

theorem injective {s r : Flags} (h : pad s=pad r) : s=r := by
  induction s generalizing r with
  | nil => cases r <;> simp_all [pad,intro4]
  | cons p s ih =>
    obtain ⟨a,b,c⟩ := p
    cases r with
    | nil => simp [pad,intro4] at h
    | cons q r =>
      obtain ⟨x,y,z⟩ := q
      simp [pad,intro4] at h
      rw [h.1,h.2.1,h.2.2.1,ih h.2.2.2]

theorem four (p : Bool × Bool × Bool) (w : Word) :
    atStep (cfg 0 (intro4 p++w)) 4=cfg 0 (w++group false p.2.2.toNat) := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;>
    simp [atStep,iterateSource,CTS.next,cfg,intro4,program,V,group,Bool.toNat] <;> decide

theorem pass (s : Flags) (v : Word) :
    atStep (cfg 0 (pad s++v)) (4*s.length)=cfg 0 (v++group false (writes s)) := by
  induction s generalizing v with
  | nil => simp [pad,writes,group];rfl
  | cons p s ih =>
    rw [List.length_cons,show 4*(s.length+1)=4+4*s.length by omega,pad,List.append_assoc,
      add,four,List.append_assoc,ih,writes,join,List.append_assoc]

end Rule30.ForwardLoom.Cadence
