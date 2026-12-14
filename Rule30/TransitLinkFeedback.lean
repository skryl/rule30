import Rule30.TransitLinkMemory

/-!
At the next launch, the written bit also participates in a nonlinear
update on the third ray. Exactly one of each pair of launches uses
it. The signs are fixed by the seed and level, independently of any
other data. The three sites in this theorem are consecutive register
addresses, which need not be consecutive spacetime cells.
-/
namespace Rule30.Transit.Link
open Arithmetic (Tape Agree)
open Ruler (frame)

def third (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :=
  memory x p r i 0 q 2

def Switch (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) (l m z : Bool) :=
  ∀ q, third x p r i (q+1) = (third x p r i q ^^
    (z ^^ ((source x p r i q ^^ l) && (target x p r i q ^^ m))))

variable {x : Row} {p i : Nat} {r : Nat → Int} {l m z : Bool}

theorem Level.nonlinear (h : Level x p r i) : ∃ l m z, Switch x p r i l m z := by
  let f := memory x p r i 0
  obtain ⟨w,l,m,z,u⟩ := Lag.gate (Lag.lookup.odd (h.digital 0) (h.digital 0) 2)
    (show 0<1 by decide) (by decide)
  refine ⟨l,m,z,fun q => ?_⟩
  have eq : Agree 2 (f q) (Lag.branch w 0 1 (source x p r i q) (target x p r i q)) := by
    intro j lt
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact memory.zero ..
    exact memory.one ..
  rw [third,third,← h.update,Lag.advance,Lag.lookup.low f f 2 _ _ eq,u]

theorem Switch.feedback (s : Switch x p r i l m z) (h : Level x p r i) (q : Nat) :
    third x p r i (q+2)=
      (third x p r i (q+1) ^^ (z ^^ (((!source x p r i q) ^^ l) &&
        (result x p r i q ^^ bias x p r i ^^ m)))) := by
  rw [s (q+1),h.alternate,h.handoff]

/-- If the first step ignores the middle address, the second consumes
its new value. Both signed gates are updated at *every* launch. -/
theorem Switch.consume (s : Switch x p r i l m z) (h : Level x p r i) (q : Nat)
    (e : source x p r i q=l) :
    third x p r i (q+1)=(third x p r i q ^^ z) ∧
    third x p r i (q+2)=
      (third x p r i q ^^ result x p r i q ^^ bias x p r i ^^ m) := by
  rw [s.feedback h,s q,e]
  cases l <;> simp [Bool.xor_assoc]

/-- Any desired middle result and old third bit, with arbitrary
additional high register data, recur in the consuming phase. -/
theorem Switch.available (s : Switch x p r i l m z) (h : Level x p r i)
    (n : Nat) (w : Tape) (v a : Bool) :
    ∃ q, q<2^(n+3) ∧ ∀ b,
      let k := q+2^(n+3)*b
      source x p r i k=l ∧ result x p r i k=v ∧ third x p r i k=a ∧
        (∀ j, j<n → memory x p r i 0 k (j+3)=w j) ∧
        third x p r i (k+2)=(a ^^ v ^^ bias x p r i ^^ m) := by
  let u : Tape := fun j => if j=0 then a else w (j-1)
  obtain ⟨q,le,all⟩ := h.cases (n+1) u l (v ^^ l)
  refine ⟨q,le,fun b => ?_⟩
  obtain ⟨e,_,mem,out⟩ := all b
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at out
  have g : third x p r i (q+2^(n+3)*b)=a := mem 0 (by omega)
  refine ⟨e,out,g,fun j lt => ?_,?_⟩
  · rw [show j+3=j+1+2 by omega,mem _ (by omega)]
    simp [u]
  rw [(s.consume h _ e).2,g,out]

end Rule30.Transit.Link
