import Rule30.TwoDuplexPair

/-!
Interpret the two physical branch wires as a short fragment of an
arbitrary two-counter program. An empty X leaves on the first
instruction. Otherwise Y sees either INC or DECJZ. The source labels
are part of the decoding convention, with no access to the initial
registers or any observation of the internal carries.
-/
namespace Rule30.Two.Duplex

variable {Q : Type} {credit : Bool} {k l x y : Nat}

def operation (credit : Bool) (paid empty : Q) : Instr Q :=
  if credit then .incY paid else .decY paid empty

def decode (credit : Bool) (skip paid empty : Q) (r : Row) (j : Int) (k l : Nat) : Config Q :=
  let z := atTime r k
  let i := pos j k
  let dest := if report z i then skip else if rejected z i l then empty else paid
  ⟨dest,output false r j k,response credit z i l⟩

theorem source (p : Q → Instr Q) (j : Int) (entry next skip paid empty : Q)
    (first : p entry=.decX next skip) (later : p next=operation credit paid empty)
    (a : space false k x) (s : space credit l y) :
    decode credit skip paid empty (start credit j k l x y) j k l =
      iterateSource (Two.step p) (⟨entry,x,y⟩ : Config Q) (if x=0 then 1 else 2) := by
  obtain ⟨_,_,w,e,_,_,b,d⟩ := pair j a s
  unfold decode
  dsimp only
  rw [w,e,b,d]
  by_cases u : x=0
  · subst x
    simp [iterateSource,Two.step,first,write]
  rw [if_neg u,iterateSource,iterateSource,iterateSource]
  have t : Two.step p ⟨entry,x,y⟩=⟨next,x-1,y⟩ := by simp [Two.step,first,u]
  rw [t]
  cases credit <;> by_cases v : y=0 <;>
    simp [Two.step,later,operation,u,v,failed,write]

theorem size (credit : Bool) (k l x y : Nat) :
    (program credit k l x y).length=k+1+l := by
  simp [program,second,bank,length];omega

theorem finite (j i : Int) (credit : Bool) (k l x y : Nat)
    (away : i<j-16*(k+1+l:Int) ∨ j+1<i) : start credit j k l x y i=false := by
  apply seed.finite
  rw [size]
  omega

/-- The same finite sizes work for either operation at every given pair
of naturals. Tighter choices, including logarithmic widths, also work. -/
theorem enough (x y : Nat) : ∃ k l, space false k x ∧ ∀ c, space c l y := by
  have grow (n : Nat) : n<4^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  exact ⟨x,y+1,grow x,fun c => by
    have h := grow (y+1)
    cases c <;> simp [space] <;> omega⟩

end Rule30.Two.Duplex
