import Rule30.TransitBracketClock

/-!
The shorter constant-gap families need only one freshly generated
symbol. Padding by full source cycles postpones its consumption,
and two additional zeros rotate the consumption to a silent phase.
-/
namespace Rule30.Transit.Bracket.Short
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot Target)
open Pulse (Word)
open Queue.Filter (Mark)
open Pilot (reaches first zeros emit)
open List (replicate)

def table : Target where
  prog := ⟨3,by decide,fun i => if i.val=0 then [true] else []⟩
  mark := ⟨2,by decide⟩
  width := 2
  expands := by decide
  fits := by intro;dsimp;split <;> decide

def appended (p : Target) (j : Nat) (b : Bool) :=
  if b then p.prog.rules (Bell.phase p j) else []

theorem head (p : Target) (j : Nat) (a : Bool) (w : Word) (h : Bell.phase p j≠p.mark) :
    reaches p j (a::w) ↔ reaches p (j+1) (w++appended p j a) := by
  cases a with
  | true => exact emit p j w h
  | false => rw [appended,if_neg (by decide),List.append_nil];exact zeros p j 1 w

def word (a b : Bool) (n : Nat) : Word := a::b::replicate n false

theorem after (p : Target) (a b : Bool) (n : Nat)
    (f : Bell.phase p 0≠p.mark) (g : Bell.phase p 1≠p.mark) :
    Mark p (word a b n) ↔ reaches p (2+n) (appended p 0 a++appended p 1 b) := by
  rw [first,word,head _ _ _ _ f,List.cons_append,head _ _ _ _ g,List.append_assoc,zeros]

theorem phase {p : Target} (s : p.prog.size=3) {j k : Nat} (e : j%3=k%3) (v : Word) :
    reaches p j v ↔ reaches p k v := by
  have a : Bell.phase p j=Bell.phase p k := by
    apply Fin.ext
    simp only [Bell.phase,s,e]
  rw [reaches,reaches,a]

theorem zero (p : Target) (n : Nat) : ¬Mark p (word false false n) := by
  have h := Queue.Filter.zero_quiet p (n+2)
  rw [List.replicate_succ,List.replicate_succ] at h
  exact h

theorem pilotWords (n : Nat) (a : n%3=0) :
    Mark pilot (word true false n) ∧ ¬Mark pilot (word false true n) ∧
      ¬Mark pilot (word true false (n+2)) := by
  have g (b c : Bool) (l : Nat) := after pilot b c l (by decide) (by decide)
  have h (v : Word) := phase (p:=pilot) (by rfl) (j:=2+n) (k:=2) (by omega) v
  have q := Drift.Hex.pair
  have u : ¬reaches pilot 2 (appended pilot 0 false++appended pilot 1 true) := by
    intro e
    apply q
    exact (g false true 0).mpr e
  rw [g,g,g,h,h,phase (p:=pilot) (by rfl) (j:=2+(n+2)) (k:=1) (by omega)]
  refine ⟨⟨0,rfl,rfl⟩,u,?_⟩
  rintro ⟨t,z⟩
  exact Drift.Hex.one ⟨t+1,z⟩

theorem tableWords (n : Nat) (a : n%3=0) :
    Mark table (word true true n) ∧ ¬Mark table (word false true n) ∧
      ¬Mark table (word true true (n+2)) := by
  have g (b c : Bool) (l : Nat) := after table b c l (by decide) (by decide)
  have h (v : Word) := phase (p:=table) (by rfl) (j:=2+n) (k:=2) (by omega) v
  rw [g,g,g,h,h,phase (p:=table) (by rfl) (j:=2+(n+2)) (k:=1) (by omega)]
  refine ⟨⟨0,rfl,rfl⟩,?_,?_⟩
  · rintro ⟨t,z⟩
    exact Queue.silent (p:=table) (c:=⟨Bell.phase table 2,[]⟩) rfl t z
  rintro ⟨t,z⟩
  cases t with
  | zero => exact absurd (congrArg Fin.val z.1) (by change ¬(1:Nat)=2;decide)
  | succ t => exact Queue.silent (p:=table) (c:=⟨Bell.phase table 2,[]⟩) rfl t z

end Rule30.Transit.Bracket.Short