import Rule30.QuickRead

/-!
Three more raw flags reach the same clock. At round 52 a
mixed AND/OR of these flags is loaded into the feedback bit.
-/
namespace Rule30.Quick.Priority

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem mixed : ∀ a b c d e : Bool,
    Value [a,b,c,d,e] 437 1 (a || b && c) ∧ Value [a,b,c,d,e] 443 1 (a || b && c) := by
  decide +kernel

theorem First.triple {f : Nat → Bool} {k : Nat} (h : First f k) :
    let j : Int := site k
    let a := f (k+1)
    let b := f (k+2)
    let c := f (k+3)
    run (wire f) 437 (j+1)=(a || b && c) ∧
      ((lamp k).fires (run (wire f) 443) ↔ (a || b && c)=true) := by
  have u : Follows f k [f (k+1),f (k+2),f (k+3),f (k+4),f (k+5)] := by
    rintro (_|_|_|_|_|i) hi
    all_goals first | rfl | (simp at hi;omega)
  obtain ⟨a,b⟩ := mixed (f (k+1)) (f (k+2)) (f (k+3)) (f (k+4)) (f (k+5))
  exact ⟨h.applyValue u a,h.report u (by decide) (by decide) b⟩

theorem First.bus {f : Nat → Bool} {k : Nat} (h : First f k) :
    let out (t : Nat) := (lamp k).fires (run (wire f) t)
    let a := f (k+1)
    let b := f (k+2)
    let c := f (k+3)
    (out 131 ↔ a=false) ∧ (out 331 ↔ (a && b)=true) ∧
      (out 339 ↔ nand a b=true) ∧ (out 347 ↔ (!a || b)=true) ∧
      (out 443 ↔ (a || b && c)=true) := by
  obtain ⟨_,_,_,_,p,_,q,_,r,_⟩ := h.pair
  exact ⟨h.read.2.1,p,q,r,h.triple.2⟩

end Rule30.Quick.Priority
