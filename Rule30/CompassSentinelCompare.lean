import Rule30.CompassSentinelSimulation

/-!
Two forward streams suffice for nonempty runs. One position
reads the initial word followed by the successive appendants
selected from the candidate prefix. The other reads the entire
candidate. Neither position needs to detect the other.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Seal (state check matchBlock)

variable (p : Target)

def output (q : p.Phase) : Word → Word
  | [] => []
  | b::u => p.emit q b++output (p.inc q) u

def scan (q : p.Phase) : Word → Word → Bool
  | [], t => t.isEmpty
  | b::u, t =>
    let block := p.emit q b
    matchBlock block t && scan (p.inc q) u (t.drop block.length)

def compare (q : p.Phase) (w u v : Word) :=
  matchBlock w (u++v) && scan p q u ((u++v).drop w.length)

theorem stream (q : p.Phase) (u t : Word) :
    scan p q u t=true ↔ t=output p q u := by
  induction u generalizing q t with
  | nil => simp [scan,output]
  | cons b u ih =>
    rw [scan,Seal.remove,output]
    simp only [ih]
    simp

theorem equality (q : p.Phase) (w u v : Word) :
    compare p q w u v=true ↔ u++v=w++output p q u := by
  rw [compare,Seal.remove]
  simp only [stream]
  simp

theorem increment (j : Nat) :
    p.inc (Bell.phase p j)=Bell.phase p (j+1) :=
  Fin.ext (Bell.rotation ..)

theorem peel (j : Nat) (b : Bool) (w u v : Word) :
    compare p (Bell.phase p j) (b::w) (b::u) v=true ↔
    compare p (Bell.phase p (j+1)) (w++Bell.emit p j b) u v=true := by
  rw [equality,equality,List.cons_append,List.cons_append,List.cons.injEq,
    output,increment,List.append_assoc]
  exact ⟨And.right,fun g => ⟨rfl,g⟩⟩

theorem valid (j : Nat) (w u v : Word) (h : Endless p (state p j w)) :
    compare p (Bell.phase p j) w u v=true ↔ check p j w u v=true := by
  induction u generalizing j w with
  | nil =>
    rw [equality,Seal.empty,output,List.append_nil,List.nil_append,eq_comm]
  | cons b u ih =>
    cases w with
    | nil => exact False.elim (h 0 rfl)
    | cons a w =>
      have r : Endless p (state p (j+1) (w++Bell.emit p j a)) := by
        rw [←Seal.consume]
        exact fun n => h (n+1)
      by_cases e : a=b
      · subst b
        rw [peel,ih _ _ r,Seal.peel]
        simp
      rw [equality,Seal.peel]
      simp [e,Ne.symm e]

end Rule30.Rotor.Front.Pair.Compass.Sentinel
