import Rule30.CompassBellCrestScopeOrbit

/-!
Find the lowest visible mismatch on either grid. A short view
may fail to see the front, but it can never see the wrong age.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)
open Center.Reverse (word)

def changed (x : Row) (j : Nat) : Bool :=
  decide (((j:Int)%143=20 ∨ (j:Int)%143=123) ∧ word x j 8≠word wall j 8)

def freshBit (j : Int) (v : Nat) : Bool :=
  if j%143=123 then decide (v=176) else decide (v=120 ∨ v=122 ∨ v=126)

def sense (x : Row) (R : Nat) : Option Bool :=
  ((List.range (R-6)).find? (changed x)).map (fun j : Nat => freshBit j (word x j 8))

variable {w : Word} {x y : Row} {R k : Nat} {i : Int}

theorem visible (h : Signature y i (k=0)) (m : Match x y R) :
    sense x R=if i+7≤↑R then some (decide (k=0)) else none := by
  have p := h.pos
  have g := h.grid
  have lower (j : Nat) (l : (j:Int)<i) (v : j+7≤R) : (!changed x j)=true := by
    rw [Bool.not_eq_true',changed,decide_eq_false_iff_not]
    rintro ⟨s,f⟩
    apply f
    rw [m.bits (by omega) (by omega)]
    exact sameWord (fun u e => h.low _ (by omega))
  rw [sense]
  split
  · rename_i u
    have f : (List.range (R-6)).find? (changed x)=some i.toNat := by
      rw [List.find?_range_eq_some,changed,decide_eq_true_eq,List.mem_range]
      rw [show (i.toNat:Int)=i by omega,m.bits p u]
      exact ⟨⟨g,h.off⟩,by omega,fun j l => lower j (by omega) (by omega)⟩
    rw [f]
    change some (freshBit i.toNat (word x i.toNat 8))=_
    rw [Option.some.injEq,show (i.toNat:Int)=i by omega,m.bits p u]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,←h.age,freshBit,fresh]
    split <;> rw [decide_eq_true_eq]
  rename_i u
  have f : (List.range (R-6)).find? (changed x)=none :=
    List.find?_range_eq_none.mpr (fun j l => lower j (by omega) (by omega))
  rw [f];rfl

theorem sensed (h : Live w k) (m : Match x (scene w k) R) :
    sense x R=some (decide (k=0)) ∨ sense x R=none := by
  obtain ⟨_,a,_⟩ := h.sign
  rw [visible a m]
  split <;> simp

theorem sensedFull (h : Live w k) (m : Match x (scene w k) R) (l : stop w.length≤R) :
    sense x R=some (decide (k=0)) := by
  obtain ⟨_,a,b⟩ := h.sign
  rw [visible a m,if_pos (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
