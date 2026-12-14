import Rule30.Quad.ShuttleReplay

/-!
A compact stationary instance. The input splits into disjoint
fields for P, Q, A and B. At tick 767 the selector C is the NOR
of P and Q. Its copy at site 43, tick 1393 decides the first
writable port, including under a single replacement of that copy.
-/
namespace Rule30.Quad.Shuttle.Mux
open Compact (Suffix)
open Radial (nor)

def near : Stage := ⟨0,1⟩
def far : Stage := ⟨2,3⟩

def word (p q a b : Bool) :=
  145606 ^^^ p.toNat ^^^ (q.toNat*4106) ^^^ (a.toNat*1664) ^^^ (b.toNat*16384)

def start (p q a b : Bool) := seed near far 0 (word p q a b)
def old (p q a b : Bool) := stored far (proceed near 0 (word p q a b))
def switched (p q a b c : Bool) := visited far 0 (overwrite (old p q a b) c)
def final (p q a b : Bool) := before near 0 (commit far (switched p q a b true))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem check : ∀ p q a b : Bool,
    let x := word p q a b
    x.testBit 0=p ∧ x.testBit 3=q ∧ x.testBit 10=a ∧ x.testBit 14=b ∧
    (old p q a b).testBit 1361=a ∧ (old p q a b).testBit 1365=b ∧
    (before near 0 x).testBit 1=(!p && q) ∧
    (switched p q a b false).testBit 1=a ∧ (final p q a b).testBit 1=b := by
  decide +kernel

def snapshot (p q a b : Bool) := run (start p q a b) 1393

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

structure Launch (x : Row) (p q a b : Bool) : Prop where
  control : Ready x 0 near far 0
  fieldP : x 1=p
  fieldQ : x 4=q
  fieldA : x 11=a
  fieldB : x 15=b
  replacedB : run x 302 15=p
  restored : run x 324 1=p
  left : run x 766 29=p
  right : run x 766 30=(!p && q)
  selector : run x 767 29=nor p q
  returned : run x 811 1=nor p q
  archive : Archive (run x 1393) 0 far near 0
  copied : run x 1393 43=nor p q
  retainedA : run x 1393 1404=a
  retainedB : run x 1393 1408=b
  packed : Suffix (run x 1393) 43 (old p q a b)

theorem launch (p q a b : Bool) : Launch (start p q a b) p q a b := by
  have h : Ready (start p q a b) 0 near far 0 := prepared _ _ _ _
  have s : Suffix (start p q a b) 1 (word p q a b) := initial _ _ _ _
  obtain ⟨cp,cq,ca,cb,ua,ub,data,_,_⟩ := check p q a b
  have e : start p q a b 1=p := (s 0).symm.trans cp
  have u : operand (start p q a b) 0 near 0=(!p && q) := (h.operand s).trans data
  have w : nor (start p q a b 1) (operand (start p q a b) 0 near 0)=nor p q := by
    rw [e,u]
    cases p <;> rfl
  have r := h.commit.1
  have z := r.store
  have t := r.written (h.proceed s)
  rw [←run_add] at z t
  have y : Suffix (snapshot p q a b) 43 (old p q a b) := t
  refine ⟨h,e,(s 3).symm.trans cq,(s 10).symm.trans ca,(s 14).symm.trans cb,
    h.store.2.trans e,h.restore.2.trans e,h.access.2.trans e,u,h.immediate.trans w,
    h.commit.2.trans w,z.1,z.2.trans (h.commit.2.trans w),
    (y 1361).symm.trans ua,(y 1365).symm.trans ub,y⟩

theorem clear (p q a b p' q' a' b' : Bool) :
    ∀ i≤42, snapshot p q a b i=snapshot p' q' a' b' i := by
  intro i hi
  have e : i≤far.slot 0 := hi
  exact (cleared (launch p q a b).archive e).trans
    (cleared (launch p' q' a' b').archive e).symm

end Rule30.Quad.Shuttle.Mux
