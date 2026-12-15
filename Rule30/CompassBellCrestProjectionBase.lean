import Rule30.CompassBellCrestPadded

/-!
Attach a phase to each nongap. At a silent aligned pass every
output block contributes a whole number of cycles. Thus every
block starts at one common phase, independent of all the other
symbols. Its children can be read by a fixed lookup.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
open Plan (Target Slot pack erase)
open Aligned (Fits increment still)

variable (p : Target)

abbrev Node := Option (p.Phase × Bool)

def paint (q : p.Phase) : List Slot → List (Node p)
  | [] => []
  | none::u => none :: paint q u
  | some b::u => some (q,b) :: paint (p.inc q) u

def children (r : p.Phase) : Node p → List (Node p)
  | none => paint p r (pack p.width [])
  | some (q,b) => paint p r (pack p.width (if b then p.prog.rules q else []))

def strip (v : Node p) : Slot := v.map Prod.snd

theorem erased (q : p.Phase) (u : List Slot) : (paint p q u).map (strip p)=u := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    cases b <;> rw [paint,List.map_cons,ih] <;> rfl

theorem length (q : p.Phase) (u : List Slot) : (paint p q u).length=u.length := by
  rw [←List.length_map (f:=strip p),erased]

theorem width (r : p.Phase) (v : Node p) : (children p r v).length=p.width := by
  cases v with
  | none => rw [children,length,Plan.pack_length (Nat.zero_le _)]
  | some v =>
    rcases v with ⟨q,b⟩
    rw [children,length,Plan.pack_length]
    cases b
    · exact Nat.zero_le _
    exact p.fits q

theorem split (q : p.Phase) (u v : List Slot) :
    paint p q (u++v)=paint p q u++paint p (Aligned.shift p q (erase u).length) v := by
  induction u generalizing q with
  | nil => simp only [List.nil_append,paint,show (erase []).length=0 by rfl,still p q 0 (Nat.zero_mod _)]
  | cons b u ih =>
    cases b with
    | none => rw [List.cons_append,paint,paint,ih];rfl
    | some b =>
      rw [List.cons_append,paint,paint,ih]
      change _= _++paint p (Aligned.shift p q (b::erase u).length) v
      rw [List.length_cons,increment];rfl

theorem independent (a : Fits p) (r q : p.Phase) (u : List Slot)
    (h : ¬p.sees q u=true) :
    paint p r (p.scan q u).cells=(paint p q u).flatMap (children p r) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | none =>
      simp only [Target.scan,paint,List.flatMap_cons,children,split,Plan.erase_pack,
        List.length_nil,still p r 0 (Nat.zero_mod _)]
      rw [ih _ h]
    | some b =>
      rw [Target.sees,Bool.or_eq_true,not_or] at h
      simp only [Target.scan,paint,List.flatMap_cons,children,split,Plan.erase_pack]
      have e : (p.emit q b).length%p.prog.size=0 := by
        cases b
        · exact Nat.zero_mod _
        exact a q (fun g => h.1 (by simp [g]))
      rw [still p _ _ e,ih _ h.2]
      rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
