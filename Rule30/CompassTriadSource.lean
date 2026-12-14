import Rule30.CompassTriadIndex

/-!
The compressed generation simulates the complete marked pass
specification. The decision procedure applies to every initial
word of every three-entry program, for every designated phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

open Plan (Target Slot erase)
open CTS (initial next)

variable (t : Target) (h : t.prog.size=3)

theorem scanEnd (q : t.Phase) (u : List Slot) :
    tint t h (t.scan q u).q=(encode (tint t h q) (erase u)).1 := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | none => exact ih _
    | some b =>
      change tint t h (t.scan (t.inc q) u).q=
        (encode (tint t h q) (b::erase u)).1
      rw [ih,later];rfl

theorem scanColors (q : t.Phase) (u : List Slot) (p : P) :
    encode p (erase (t.scan q u).cells)=
      step (table t h) (p,(encode (tint t h q) (erase u)).2) := by
  have k (x : List Bool) (v : List Slot) :
      erase (Plan.pack t.width x ++ v)=x++erase v := by
    unfold erase
    rw [List.filterMap_append]
    rw [show List.filterMap id (Plan.pack t.width x)=x from Plan.erase_pack ..]
  induction u generalizing q p with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | none =>
      rw [Target.scan,k]
      exact ih _ _
    | some b =>
      rw [Target.scan,k]
      change encode p (t.emit q b++erase (t.scan (t.inc q) u).cells)=
        step (table t h) (p,(encode (tint t h q) (b::erase u)).2)
      cases b with
      | false =>
        have y := ih (t.inc q) p
        rw [later] at y
        exact y
      | true =>
        rw [Target.emit,if_pos rfl,joinedAt,spawn,ih,later]
        rfl

theorem nextView (s : t.Frame) :
    view t h (t.advance s)=step (table t h) (view t h s) := by
  rw [view,Target.advance,scanEnd,scanColors]
  rfl

theorem along (s : t.Frame) (n : Nat) :
    view t h (iterateSource t.advance s n)=
      iterateSource (step (table t h)) (view t h s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,iterateSource,ih,nextView]

theorem hits (s : t.Frame) (n : Nat) :
    t.reports (iterateSource t.advance s n) ↔
      marked (iterateSource (step (table t h)) (view t h s) n) := by
  rw [←along]
  exact reads t h _ _

theorem allPasses (s : t.Frame) :
    Halts t.advance t.reports s ↔ Halts (step (table t h)) marked (view t h s) :=
  ⟨fun ⟨n,g⟩ => ⟨n,(hits t h _ _).mp g⟩,fun ⟨n,g⟩ => ⟨n,(hits t h _ _).mpr g⟩⟩

def decideThree (w : List Bool) :=
  decideMark (table t h) (view t h (t.start w))

theorem allTables (w : List Bool) :
    decideThree t h w=true ↔ Halts next t.marked (initial t.prog w) := by
  rw [decideThree,correct,←allPasses,←t.reach_iff,t.source_start]

theorem bounded (w : List Bool) :
    Halts next t.marked (initial t.prog w) ↔
      ∃ n≤fuel (view t h (t.start w)).2.length, t.reports (iterateSource t.advance (t.start w) n) := by
  constructor
  · intro g
    obtain ⟨n,e,f⟩ := when ((allTables t h w).mpr g)
    exact ⟨n,e,(hits t h _ _).mpr f⟩
  rintro ⟨n,_,f⟩
  rw [←t.source_start,t.reach_iff]
  exact ⟨n,f⟩

end Rule30.Rotor.Front.Pair.Compass.Triad
