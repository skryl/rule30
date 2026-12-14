import Rule30.WatchHeadCompareCycle

/-!
A shorter interface to the two-record writer. Only 18 cells are
needed. Ten ticks change X or Y and keep a fixed one and a fixed
zero around them. One further tick sends NOR of the new pair. The
first control and both stored values can be changed independently
in the corresponding diagnostic comparisons.
-/
namespace Rule30.HeadCascade
open HeadCompare (near writeX Fields change replace)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)

def word (x r : Bool) := join 1 17 (near x false true) (!r).toNat
def Gate (v : Row) (j : Int) (x r : Bool) := Has v j 18 (word x r)

structure Written (v : Row) (j : Int) (x y : Bool) : Prop where
  fields : Fields v j x y true
  guard : v (j+3)=false

def low (x y : Bool) := 1+2*x.toNat+4*y.toNat
def nor (x y : Bool) := !(x || y)

theorem extra (v : Row) (j : Int) (n : Nat) :
    ∃ z : Fin (2^n), Has v j n z.val := by
  let f (i : Nat) := v (j+i)
  refine ⟨⟨_,pack_lt f n⟩,?_⟩
  intro i hi
  simp [f,pack_bit,hi]

variable {v : Row} {j : Int} {x y r : Bool}

theorem Gate.prefix (h : Gate v j x r) : Has v j 17 (near x false true) :=
  (Has.split (n:=17) (m:=1) (a:=near x false true) (b:=(!r).toNat) h).1

theorem Gate.read (h : Gate v j x r) :
    Fields v j x false true ∧ v (j+17)=(!r) := by
  have u : ∀ x r : Bool, (word x r).testBit 1=x ∧ (word x r).testBit 2=false ∧
      (word x r).testBit 0=true ∧ (word x r).testBit 17=(!r) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := u x r
  have t := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at t
  exact ⟨⟨(h 1 (by decide)).symm.trans a,(h 2 (by decide)).symm.trans b,
    t.symm.trans c⟩,(h 17 (by decide)).symm.trans d⟩

theorem Gate.switch (h : Gate v j x r) (p : Bool) : Gate (change v j p) j x p := by
  have u : ∀ x r p : Bool, ∀ i : Fin 18, (word x p).testBit i.val =
      if i.val=17 then !p else (word x r).testBit i.val := by decide +kernel
  intro i hi
  rw [u x r p ⟨i,hi⟩,change,HeadSplit.put]
  simp only [show j+↑i=j+17 ↔ i=17 by omega,h i hi]

private theorem table : ∀ x r : Bool, ∀ u : Fin 64,
    agree 4 (evolve (join 1 18 (word x r) u.val) 10) (low (writeX x r) r)=true := by
  decide +kernel

private theorem recorded (h : Has v j 4 (low x y)) : Written v j x y := by
  have u : ∀ x y : Bool, (low x y).testBit 1=x ∧ (low x y).testBit 2=y ∧
      (low x y).testBit 0=true ∧ (low x y).testBit 3=false := by decide +kernel
  obtain ⟨a,b,c,d⟩ := u x y
  have t := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at t
  exact ⟨⟨(h 1 (by decide)).symm.trans a,(h 2 (by decide)).symm.trans b,
    t.symm.trans c⟩,(h 3 (by decide)).symm.trans d⟩

theorem Gate.write (h : Gate v j x r) :
    Written (run v 10) (j+10) (writeX x r) r := by
  obtain ⟨u,t⟩ := extra v (j+↑(18:Nat)) 6
  have c := (Has.append h t).after 10 (m:=4) (by decide)
  exact recorded (c.replace (Nat.le_refl _) (table x r u))

theorem Written.emit (h : Written v j x y) : step v (j+1)=nor x y := by
  rw [step,Int.add_sub_cancel,h.fields.2.2,h.fields.1,show j+1+1=j+2 by omega,h.fields.2.1]
  cases x <;> cases y <;> rfl

theorem Written.beacon (h : Written v j x y) :
    ∃ i : Nat, i<4 ∧ step v (j+1+i)=true := by
  have a : ∀ x y p q : Bool, nor x y=true ∨ localRule x y false=true ∨
      localRule y false p=true ∨ localRule false p q=true := by decide
  rcases a x y (v (j+4)) (v (j+5)) with a|a|a|a
  · exact ⟨0,by decide,by rw [Int.natCast_zero,Int.add_zero,h.emit,a]⟩
  · refine ⟨1,by decide,?_⟩
    rw [step,show j+1+↑(1:Nat)-1=j+1 by omega,show j+1+↑(1:Nat)=j+2 by omega,
      show j+2+1=j+3 by omega,h.fields.1,h.fields.2.1,h.guard]
    exact a
  · refine ⟨2,by decide,?_⟩
    rw [step,show j+1+↑(2:Nat)-1=j+2 by omega,show j+1+↑(2:Nat)=j+3 by omega,
      show j+3+1=j+4 by omega,h.fields.2.1,h.guard]
    exact a
  refine ⟨3,by decide,?_⟩
  rw [step,show j+1+↑(3:Nat)-1=j+3 by omega,show j+1+↑(3:Nat)=j+4 by omega,
    show j+4+1=j+5 by omega,h.guard]
  exact a

theorem Written.patch (h : Written v j x y) (u w : Bool) :
    Written (replace v j u w) j u w := by
  constructor
  · simp [Fields,replace,h.fields.2.2,show j≠j+1 by omega,show j≠j+2 by omega]
  simp [replace,h.guard]

theorem Written.below (h : Written v j x y) (u w : Bool) (i : Int) (hi : i<j+1) :
    step (replace v j u w) i=step v i := by
  by_cases k : i=j
  · rw [k,step,step]
    simp [replace,localRule,h.fields.2.2,show j≠j+1 by omega,show j≠j+2 by omega,
      show j-1≠j+1 by omega,show j-1≠j+2 by omega]
  have a (k : Int) (l : k≤j) : replace v j u w k=v k := by
    rw [replace,if_neg (by omega),if_neg (by omega)]
  rw [step,step,a _ (by omega),a _ (by omega),a _ (by omega)]

end Rule30.HeadCascade
