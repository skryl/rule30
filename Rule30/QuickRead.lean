import Rule30.QuickStream

/-!
The first active station receives the next raw bit from 42 sites
away, then combines it with the one 84 sites away. The original bit
is recovered by a subsequent NAND update.
-/
namespace Rule30.Quick.Priority

abbrev Value (l : List Bool) (t i : Nat) (b : Bool) :=
  i+7<(scan (take (true::l)) t).2 ∧ (scan (take (true::l)) t).1.testBit (i+7)=b

variable {f : Nat → Bool} {k : Nat} {l : List Bool}

theorem First.applyValue (h : First f k) (a : Follows f k l)
    {t i : Nat} {b : Bool} (v : Value l t i b) :
    run (wire f) t (↑(site k)+↑i)=b :=
  (h.sample a _ _ v.1).trans v.2

theorem First.report (h : First f k) (a : Follows f k l)
    {t : Nat} {b : Bool} (d : 21≤t) (e : (t-21)%8=6) (v : Value l t 1 b) :
    (lamp k).fires (run (wire f) t) ↔ b=true := by
  have q := h.late (t-21)
  have r : run (wire f) t (↑(site k)+1)=b := h.applyValue a v
  rw [show 21+(t-21)=t by omega,e,r] at q
  simpa using q

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem bit : ∀ a : Bool, Value [a] 125 4 (!a) ∧ Value [a] 131 1 (!a) ∧
    Value [a] 131 2 a ∧ Value [a] 131 3 a ∧ Value [a] 131 4 a ∧ Value [a] 131 5 a := by
  decide +kernel

theorem First.read (h : First f k) :
    let j : Int := site k
    let a := f (k+1)
    let y := run (wire f) 131
    run (wire f) 125 (j+4)=(!a) ∧ ((lamp k).fires y ↔ a=false) ∧
      y (j+2)=a ∧ y (j+3)=a ∧ y (j+4)=a ∧ y (j+5)=a := by
  have u : Follows f k [f (k+1)] := by
    intro i hi
    rw [show i=0 by simp at hi;omega]
    rfl
  obtain ⟨v,w,r,s,t,q⟩ := bit (f (k+1))
  exact ⟨h.applyValue u v,by simpa using h.report u (by decide) (by decide) w,
    h.applyValue u r,h.applyValue u s,h.applyValue u t,h.applyValue u q⟩

abbrev Handshake (l : List Bool) (a b : Bool) :=
  Value l 325 1 true ∧ Value l 325 3 false ∧ Value l 325 4 false ∧ Value l 325 5 (a && b) ∧
  Value l 331 1 (a && b) ∧ Value l 333 1 (nand a b) ∧
  Value l 339 1 (nand a b) ∧ Value l 341 1 (!a || b) ∧
  Value l 347 1 (!a || b) ∧ Value l 349 1 a

private theorem chain : ∀ a b c d : Bool, Handshake [a,b,c,d] a b := by decide +kernel

theorem First.pair (h : First f k) :
    let j : Int := site k
    let a := f (k+1)
    let b := f (k+2)
    let y := run (wire f) 325
    y (j+1)=true ∧ y (j+3)=false ∧ y (j+4)=false ∧ y (j+5)=(a && b) ∧
    ((lamp k).fires (run (wire f) 331) ↔ (a && b)=true) ∧
    run (wire f) 333 (j+1)=nand a b ∧
    ((lamp k).fires (run (wire f) 339) ↔ nand a b=true) ∧
    run (wire f) 341 (j+1)=(!a || b) ∧
    ((lamp k).fires (run (wire f) 347) ↔ (!a || b)=true) ∧
    run (wire f) 349 (j+1)=a := by
  have u : Follows f k [f (k+1),f (k+2),f (k+3),f (k+4)] := by
    rintro (_|_|_|_|i) hi
    all_goals first | rfl | (simp at hi;omega)
  obtain ⟨p,q,r,s,t,a,b,c,d,g⟩ := chain (f (k+1)) (f (k+2)) (f (k+3)) (f (k+4))
  exact ⟨h.applyValue u p,h.applyValue u q,h.applyValue u r,h.applyValue u s,
    h.report u (by decide) (by decide) t,h.applyValue u a,h.report u (by decide) (by decide) b,
    h.applyValue u c,h.report u (by decide) (by decide) d,h.applyValue u g⟩

end Rule30.Quick.Priority
