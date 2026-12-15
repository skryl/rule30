import Rule30.TwoDuplexSignLink

/-!
Decode two successive instructions of an arbitrary Minsky table.
The second operation, the exit label and both natural values are
selected by physical signals. The signed representation permits
one fixed Y bank even when the two exits require opposite updates.
-/
namespace Rule30.Two.Duplex.Signed
open Ruler
variable {Q : Type} {k l x y : Nat}

def decode (paid empty : Bool → Q) (r : Row) (j : Int) (k l : Nat) : Config Q :=
  let w := atTime r k
  let i := pos j k
  let b := report w i
  let z := frame w 8
  let dest := if rejected z (i-16) l then empty b else paid b
  ⟨dest, output false r j k, read z (i-16) l⟩

theorem action (p : Q → Instr Q) (q paid empty : Q) (c : Bool) (x y : Nat)
    (op : p q=operation c paid empty) :
    Two.step p ⟨q,x,y⟩=⟨if bad y c then empty else paid,x,move y c⟩ := by
  cases c <;> by_cases e : y=0 <;> simp [Two.step,op,operation,bad,move,e]

theorem law (p : Q → Instr Q) (j : Int) (entry : Q) (op paid empty : Bool → Q)
    (policy : Policy) (first : p entry=.decX (op false) (op true))
    (second : ∀ b, p (op b)=operation (policy b) (paid b) (empty b))
    (r : Row) (w : output false r j k=x-1)
    (h : Result (atTime r k) (pos j k) l y policy (decide (x=0))) :
    decode paid empty r j k l=iterateSource (Two.step p) (⟨entry,x,y⟩ : Config Q) 2 := by
  obtain ⟨e,_,_,_,_,z,d,_⟩ := h
  have t : Two.step p ⟨entry,x,y⟩=⟨op (decide (x=0)),x-1,y⟩ := by
    by_cases v : x=0 <;> simp [Two.step,first,v]
  rw [iterateSource,iterateSource,iterateSource,t,action _ _ _ _ _ _ _ (second _)]
  dsimp only [decode]
  rw [w,e,z,d]

theorem source (p : Q → Instr Q) (j : Int) (entry : Q) (op paid empty : Bool → Q)
    (policy : Policy) (first : p entry=.decX (op false) (op true))
    (second : ∀ b, p (op b)=operation (policy b) (paid b) (empty b))
    (a : space false k x) (s : room l y) :
    decode paid empty (board policy j k l x y) j k l =
      iterateSource (Two.step p) (⟨entry,x,y⟩ : Config Q) 2 := by
  obtain ⟨_,_,w,r⟩ := chain policy j a s
  exact law p j entry op paid empty policy first second _ w r

/-- At the handoff, either decision can be prescribed. A single fresh
bit controls the physical branch flag, the Y direction, the final test
and the new amount. The Y operand is unchanged at all its openings. -/
theorem opposed (j : Int) (a : space false k x) (s : room l y) :
    let r := atTime (board id j k l x y) k
    let i := pos j k
    let runY := fun b => frame (change r i b) 8
    let t := i-16
    (∀ u≠i, change r i false u=change r i true u) ∧
    raw (runY false) t l=y ∧ raw (runY true) t l=y ∧
    read (runY false) t l=y-1 ∧ read (runY true) t l=y+1 ∧
    rejected (runY false) t l=decide (y=0) ∧ rejected (runY true) t l=false := by
  obtain ⟨f,_,_,u,_,_,v,w,_⟩ := choose id j a s false
  obtain ⟨g,_,_,z,_,_,d,e,_⟩ := choose id j a s true
  exact ⟨fun i h => (f i h).trans (g i h).symm,u,z,w,e,by simpa [bad] using v,d⟩

theorem replies (p : Policy) (j : Int) (a : space false k x) (s : room l y) :
    let r := board p j k l x y
    run r (8*k) (j-8*k)=decide (x=0) ∧
    run r (8*(k+1)) (j-8*(k+1:Int))=p (decide (x=0)) ∧
    run r (8*stages k l) (j-8*stages k l)=bad y (p (decide (x=0))) := by
  obtain ⟨_,z,_,r⟩ := chain p j a s
  dsimp only
  rw [← point,← point,← (timings _ _ _ 0).2.1]
  exact ⟨z,r.2.1,(terminal r).1⟩

end Rule30.Two.Duplex.Signed
