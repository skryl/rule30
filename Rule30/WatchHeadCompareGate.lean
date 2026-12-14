import Rule30.WatchHeadCompareArrival

/-!
The comparison changes exactly one of two literal record values in
ten ticks. A further four ticks use the changed value and ignore the
other one. The read law is valid even after independent replacements
of both record sites. No replacements occur in the simulation.
-/
namespace Rule30.HeadCompare
open Packet (Has evolve agree)

def writeX (x r : Bool) := x ^^ !r
def writeY (y r : Bool) := y ^^ r
def select (x y r : Bool) := if r then y else x
def read (x y z r : Bool) := z ^^ !select x y r
def save (x y z r e : Bool) : Nat :=
  (if r then 0x70 else if e then 0xb0 else 0x1e0) + 2*x.toNat + 4*y.toNat + z.toNat

def Fields (v : Row) (j : Int) (x y z : Bool) :=
  v (j+1)=x ∧ v (j+2)=y ∧ v j=z

def Saved (v : Row) (j : Int) (x y z r e : Bool) :=
  Has v j 9 (save x y z r e)

def replace (v : Row) (j : Int) (p q : Bool) : Row := fun i =>
  if i=j+1 then p else if i=j+2 then q else v i

variable {v : Row} {j : Int} {x y z r e : Bool}

private theorem field {w n : Nat} (h : Has v j n w) (b : 3≤n)
    (u : w.testBit 1=x ∧ w.testBit 2=y ∧ w.testBit 0=z) :
    Fields v j x y z := by
  have t := h 0 (by omega)
  rw [Int.natCast_zero,Int.add_zero] at t
  exact ⟨(h 1 (by omega)).symm.trans u.1,(h 2 (by omega)).symm.trans u.2.1,
    t.symm.trans u.2.2⟩

theorem Offered.load (h : Offered v j x y z r e) :
    Fields v j x y z ∧ v (j+17)=(!r) := by
  have k : ∀ x y z r e : Bool, (offer x y z r e).testBit 1=x ∧
      (offer x y z r e).testBit 2=y ∧ (offer x y z r e).testBit 0=z ∧
      (offer x y z r e).testBit 17=(!r) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := k x y z r e
  exact ⟨field h (by decide) ⟨a,b,c⟩,(h 17 (by decide)).symm.trans d⟩

theorem Offered.write (h : Offered v j x y z r e) :
    Saved (run v 10) (j+10) (writeX x r) (writeY y r) z r e := by
  have k : ∀ x y z r e : Bool,
      agree 9 (evolve (offer x y z r e) 10) (save (writeX x r) (writeY y r) z r e)=true := by
    decide +kernel
  exact ((Has.after h 10 (m:=9) (by decide))).replace (Nat.le_refl _) (k x y z r e)

theorem Saved.values (h : Saved v j x y z r e) :
    Fields v j x y z ∧ v (j+4)=(r || e) := by
  have k : ∀ x y z r e : Bool, (save x y z r e).testBit 1=x ∧
      (save x y z r e).testBit 2=y ∧ (save x y z r e).testBit 0=z ∧
      (save x y z r e).testBit 4=(r || e) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := k x y z r e
  exact ⟨field h (by decide) ⟨a,b,c⟩,(h 4 (by decide)).symm.trans d⟩

theorem Saved.use (h : Saved v j x y z r e) :
    run v 4 (j+4)=read x y z (r || e) := by
  have u := Has.after h 4 (m:=1) (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  have k : ∀ x y z r e : Bool,
      (evolve (save x y z r e) 4).testBit 0=read x y z (r || e) := by decide +kernel
  exact u.symm.trans (k x y z r e)

theorem Saved.substitute (h : Saved v j x y z r e) (p q : Bool) :
    Saved (replace v j p q) j p q z r e := by
  have k : ∀ x y z r e p q : Bool, ∀ i : Fin 9,
      (save p q z r e).testBit i.val =
      (if i.val=1 then p else if i.val=2 then q else (save x y z r e).testBit i.val) := by
    decide +kernel
  intro i hi
  rw [k x y z r e p q ⟨i,hi⟩,replace]
  simp only [show j+↑i=j+1 ↔ i=1 by omega,show j+↑i=j+2 ↔ i=2 by omega,h i hi]

theorem Saved.test (h : Saved v j x y z r e) (p q : Bool) :
    run (replace v j p q) 4 (j+4)=read p q z (r || e) :=
  (h.substitute p q).use

theorem Offered.answer (h : Offered v j x y z r e) (g : (r || e)=r) :
    run v 14 (j+14)=(z ^^ select x y r) := by
  have f := h.write.use
  rw [←run_add,show j+10+4=j+14 by omega,g] at f
  exact f.trans (by cases r <;> simp [read,writeX,writeY,select])

end Rule30.HeadCompare
