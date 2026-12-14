import Rule30.Quad.RadialTransfer
import Rule30.Quad.RadialWord

/-!
Four independently loaded sites. The first gate's answer chooses which of
two stored bits to read after the clear. With both selector inputs high
the same read law holds after replacing just the computed answer by either
bit. Two more high sites retain the original records through every read.
-/
namespace Rule30.Quad.Radial.Mux
open Compact (Suffix drive back)
open Center (driven)
open Motion (Left)

def word (p q a b : Bool) : Nat :=
  0xfc4a770 ||| p.toNat ||| (q.toNat <<< 1) ||| (a.toNat <<< 31) ||| (b.toNat <<< 38)

def start (p q a b : Bool) := seed 1 (word p q a b)

def cut (p q a b e : Bool) := put (step (start p q a b)) 1 e
def first (p q a b e : Bool) := (driven (word p q a b) true &&& 0xfffffffffe) ||| e.toNat

def follow (a : Nat) := drive (back (Flight.project a) 15) 213 8

def admits (p q a b e : Bool) : Bool :=
  (e == nor p q) || (p && q) || (!p && !q && (a != b))

variable {x : Row} {u : Nat} {p q a b e : Bool}

theorem set (p q a b : Bool) :
    start p q a b 1=p ∧ start p q a b 2=q ∧ start p q a b 32=a ∧ start p q a b 39=b := by
  have s := initial 1 (word p q a b)
  have fields : ∀ p q a b : Bool,
      let w := word p q a b
      w.testBit 0=p ∧ w.testBit 1=q ∧ w.testBit 31=a ∧ w.testBit 38=b := by decide +kernel
  exact ⟨(s 0).symm.trans (fields p q a b).1,(s 1).symm.trans (fields p q a b).2.1,
    (s 31).symm.trans (fields p q a b).2.2.1,(s 38).symm.trans (fields p q a b).2.2.2⟩

theorem separate (p q a b p' q' a' b' : Bool) (i : Int)
    (h : i≠1) (k : i≠2) (m : i≠32) (n : i≠39) :
    start p q a b i=start p' q' a' b' i := by
  unfold start seed
  split
  · rfl
  have term (u : Bool) (j : Nat) (e : (i-1).toNat≠j) :
      (u.toNat <<< j).testBit (i-1).toNat=false := by
    cases u <;> simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] <;> omega
  have zero (u : Bool) : u.toNat.testBit (i-1).toNat=false := by
    simpa using term u 0 (by omega)
  simp only [word,Nat.testBit_or,zero,term _ 1 (by omega),term _ 31 (by omega),term _ 38 (by omega)]

theorem issue (p q a b : Bool) : step (start p q a b) 1=nor p q := by
  have h := (prepared 1 (word p q a b)).issue.2
  change step (start p q a b) 1 = nor (start p q a b 1) (start p q a b 2) at h
  rwa [(set p q a b).1,(set p q a b).2.1] at h

theorem ordinary (p q a b : Bool) : cut p q a b (nor p q)=step (start p q a b) := by
  funext i
  rw [cut,put]
  split
  · subst i;exact (issue _ _ _ _).symm
  rfl

theorem one_change (p q a b : Bool) (i : Int) :
    cut p q a b (!nor p q) i ≠ step (start p q a b) i ↔ i=1 := by
  by_cases hit : i=1
  · simp [cut,put,hit,issue]
  simp [cut,put,hit]

private theorem begun (p q a b e : Bool) :
    Left (cut p q a b e) 0 (load 1) ∧
    Suffix (cut p q a b e) 1 (first p q a b e) := by
  have r := prepared 1 (word p q a b)
  constructor
  · intro i
    rw [cut,put,if_neg (by omega)]
    exact r.issue.1 i
  have s := (Suffix.pulse (j:=0) (initial 1 (word p q a b)))
  have w : seed 1 (word p q a b) 0=true := by
    rw [Ready,←fixed] at r
    exact r.head
  rw [w] at s
  have fields : ∀ p q a b e : Bool,
      (first p q a b e).testBit 0=e ∧ first p q a b e / 2=driven (word p q a b) true / 2 :=
    by decide +kernel
  intro i
  rw [cut,put]
  cases i with
  | zero =>
    rw [if_pos (by decide)]
    exact (fields _ _ _ _ _).1
  | succ i =>
    rw [if_neg (by omega),Nat.testBit_succ,(fields _ _ _ _ _).2,←Nat.testBit_succ]
    exact s _

private theorem reach (h : Left x 0 (load 1)) (s : Suffix x 1 u) :
    Ready (run x 172) 1 1 ∧ Suffix (run x 172) 2 (follow u) := by
  have z := Flight.transmit h
  have r := z.2.advance (k:=15) z.1 (top 1)
  have t := Flight.deliver r.1 r.2
  have a := Flight.project_ok (j:=0) h s
  have g := a.back (n:=15) z.2 z.1 (top 1)
  have w := g.script t.2.2
  rw [←run_add,←run_add] at t w
  exact ⟨t.1,w⟩

private theorem checks (p q a b e : Bool) (h : admits p q a b e=true) :
    let v := follow (first p q a b e)
    let w := cycle 1 v
    v.testBit 0=e ∧ v.testBit 1=(!e) ∧
    w.testBit 0=false ∧ w.testBit 1=(if e then a else b) ∧
    v.testBit 203=a ∧ v.testBit 210=b ∧ w.testBit 375=a ∧ w.testBit 382=b := by
  revert h
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 30000000 in
  decide +revert +kernel

structure Read (x : Row) (a b e : Bool) : Prop where
  firstGate : Ready (run x 172) 1 1
  selector : run x 172 2=e
  dual : run x 172 3=(!e)
  beforeA : run x 172 205=a
  beforeB : run x 172 212=b
  cleared : run x 173 2=false
  secondGate : Ready (run x 345) 2 1
  empty : run x 345 3=false
  data : run x 345 4=(if e then a else b)
  afterA : run x 345 378=a
  afterB : run x 345 385=b
  write : run x 346 3=(!(if e then a else b))
  thirdGate : Ready (run x 518) 3 1
  returned : run x 518 4=(!(if e then a else b))

set_option maxRecDepth 30000 in
theorem select (p q a b e : Bool) (h : admits p q a b e=true) :
    Read (cut p q a b e) a b e := by
  let x := cut p q a b e
  obtain ⟨f,w⟩ := begun p q a b e
  obtain ⟨g,s⟩ := reach f w
  obtain ⟨s0,s1,t0,t1,a0,b0,a1,b1⟩ := checks p q a b e h
  have r := g.next.1
  have t := g.move s
  rw [←run_add] at t r
  have l : run x 172 2=e := (s 0).symm.trans s0
  have k : run x 172 3=(!e) := (s 1).symm.trans s1
  have u : run x 345 3=false := (t 0).symm.trans t0
  have m : run x 345 4=(if e then a else b) := (t 1).symm.trans t1
  have y : Ready (run x 345) 2 1 := r
  have z : value (run x 345) 2=(!(if e then a else b)) := by
    change nor (run x 345 3) (run x 345 4)=_
    rw [u,m,nor,Bool.false_or]
  have next := y.next
  rw [←run_add,z] at next
  refine ⟨g,l,k,(s 203).symm.trans a0,(s 210).symm.trans b0,?_,y,u,m,
    (t 375).symm.trans a1,(t 382).symm.trans b1,?_,next.1,next.2⟩
  · have c : value (run x 172) 1=false := by
      change nor (run x 172 2) (run x 172 3)=_
      rw [l,k,nor]
      cases e <;> rfl
    exact g.issue.2.trans c
  exact y.issue.2.trans z

theorem autonomous (p q a b : Bool) :
    Read (step (start p q a b)) a b (nor p q) := by
  rw [←ordinary]
  exact select p q a b _ (by simp [admits])

theorem override (a b e : Bool) : Read (cut true true a b e) a b e :=
  select _ _ _ _ _ (by simp [admits])

end Rule30.Quad.Radial.Mux
