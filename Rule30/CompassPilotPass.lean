import Rule30.CompassRingTrial

/-!
A special property of the three-entry pilot. Before a mark, each
one produces exactly one one in a two-bit pair. Retain the phase
of every one in order and the phase at the end of the pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Plan (pilot Slot erase)
open Pulse (Word)

abbrev P := Fin 3

def inc (q : P) : P := pilot.inc q

def finish : P → Word → P
  | q, [] => q
  | q, _::w => finish (inc q) w

def tags : P → Word → List P
  | _, [] => []
  | q, b::w => if b then q :: tags (inc q) w else tags (inc q) w

def duo (q : P) : Word := if q=0 then [true,false] else [false,true]
def expand (u : List P) := u.flatMap duo

def emit (b : Bool) (q : P) : Word :=
  if b then duo q else []

theorem unmarked (q : P) (b : Bool) (h : b=true → q≠2) :
    pilot.emit q b=emit b q := by
  have g : ∀ q : P, ∀ b : Bool, (b=true → q≠2) → pilot.emit q b=emit b q := by
    decide +kernel
  exact g q b h

theorem first (q : P) (b : Bool) (w : Word) :
    expand (tags q (b::w))=emit b q++expand (tags (inc q) w) := by
  cases b <;> simp [expand,tags,emit]

theorem reads (q : P) (u : List Slot) :
    pilot.sees q u=true ↔ 2∈tags q (erase u) := by
  induction u generalizing q with
  | nil => simp [Plan.Target.sees,erase,tags]
  | cons a u ih =>
    cases a with
    | none => exact ih q
    | some b =>
      change ((q == (2:P) && b) || pilot.sees (inc q) u)=true ↔
        2∈tags q (b::erase u)
      rw [Bool.or_eq_true,ih,tags]
      cases b with
      | false => simp
      | true =>
        simp only [Bool.and_true,beq_iff_eq,if_true,List.mem_cons]
        rw [eq_comm (a:=q)]

theorem nextPass (q : P) (u : List Slot) (h : 2∉tags q (erase u)) :
    (pilot.scan q u).q=finish q (erase u) ∧
      erase (pilot.scan q u).cells=expand (tags q (erase u)) := by
  induction u generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    cases a with
    | none =>
      obtain ⟨f,e⟩ := ih q h
      simp only [Plan.Target.scan,List.nil_append]
      exact ⟨f,e⟩
    | some b =>
      change 2∉tags q (b::erase u) at h
      have g : b=true → q≠2 := by
        rintro rfl rfl
        simp [tags] at h
      have z : 2∉tags (inc q) (erase u) := by
        cases b <;> simp [tags] at h <;> simp_all
      obtain ⟨f,e⟩ := ih (inc q) z
      refine ⟨f,?_⟩
      change erase (Plan.pack pilot.width (pilot.emit q b)++(pilot.scan (inc q) u).cells)=
        expand (tags q (b::erase u))
      rw [first]
      unfold erase
      rw [List.filterMap_append]
      change erase (Plan.pack pilot.width (pilot.emit q b))++erase (pilot.scan (inc q) u).cells=_
      rw [Plan.erase_pack,unmarked _ _ g,e]
      rfl

end Rule30.Rotor.Front.Pair.Compass.Pilot
