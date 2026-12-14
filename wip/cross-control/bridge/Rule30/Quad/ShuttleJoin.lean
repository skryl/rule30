import Rule30.Quad.ShuttleBranch

/-!
One common output for two physically distinct sources on the
stationary shuttle. The two presentations of B have opposite
polarity. At home the selected bit has its original polarity.
-/
namespace Rule30.Quad.Shuttle.Join
open Mux (near far)
open Compact (Suffix)
open Radial (nor put)

def word (p q a b : Bool) :=
  1134980 ^^^ (p.toNat*394573) ^^^ (q.toNat*1572864) ^^^
    (a.toNat*28672) ^^^ (b.toNat*2096)

def start (p q a b : Bool) := seed near far 0 (word p q a b)
def snapshot (p q a b : Bool) := run (start p q a b) 1393
def archive (w : Nat) := stored far (Shuttle.proceed near 0 w)
def path (w : Nat) (c : Bool) := visited far 0 (overwrite (archive w) c)

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

private theorem check : ∀ p q a b : Bool,
    let w := word p q a b
    let k := path w false
    w.testBit 0=p ∧ w.testBit 19=q ∧ w.testBit 13=a ∧ w.testBit 4=b ∧
    (before near 0 w).testBit 1=(!p && q) ∧
    (archive w).testBit 1365=a ∧ (archive w).testBit 1031=b ∧
    k.testBit 1=a ∧
    (∀ d, (onward (rewriteSecond k d)).testBit 1=false) ∧
    (onward (path w true)).testBit 1=(!b) := by decide +kernel

set_option maxHeartbeats 4000000

structure Launch (x : Row) (p q a b : Bool) : Prop where
  control : Ready x 0 near far 0
  fieldP : x 1=p
  fieldQ : x 20=q
  fieldA : x 14=a
  fieldB : x 5=b
  firstRecord : run x 302 15=p
  firstReload : run x 324 1=p
  firstLeft : run x 766 29=p
  firstRight : run x 766 30=(!p && q)
  selector : run x 767 29=nor p q
  home : run x 811 1=nor p q
  ready : Archive (run x 1393) 0 far near 0
  copied : run x 1393 43=nor p q
  retainedA : run x 1393 1408=a
  retainedB : run x 1393 1074=b
  packed : Suffix (run x 1393) 43 (archive (word p q a b))

theorem launch (p q a b : Bool) : Launch (start p q a b) p q a b := by
  have h : Ready (start p q a b) 0 near far 0 := prepared _ _ _ _
  have s : Suffix (start p q a b) 1 (word p q a b) := initial _ _ _ _
  obtain ⟨cp,cq,ca,cb,data,ua,ub,_,_,_⟩ := check p q a b
  have e : start p q a b 1=p := (s 0).symm.trans cp
  have u : operand (start p q a b) 0 near 0=(!p && q) := (h.operand s).trans data
  have w : nor (start p q a b 1) (operand (start p q a b) 0 near 0)=nor p q := by
    rw [e,u]
    cases p <;> rfl
  have r := h.commit.1
  have z := r.store
  have t := r.written (h.proceed s)
  rw [←run_add] at z t
  have y : Suffix (snapshot p q a b) 43 (archive (word p q a b)) := t
  exact ⟨h,e,(s 19).symm.trans cq,(s 13).symm.trans ca,(s 4).symm.trans cb,
    h.store.2.trans e,h.restore.2.trans e,h.access.2.trans e,u,h.immediate.trans w,
    h.commit.2.trans w,z.1,z.2.trans (h.commit.2.trans w),
    (y 1365).symm.trans ua,(y 1031).symm.trans ub,y⟩

theorem reset (p q a b p' q' a' b' : Bool) :
    ∀ i≤42, snapshot p q a b i=snapshot p' q' a' b' i := by
  intro i hi
  have e : i≤far.slot 0 := hi
  exact (cleared (launch p q a b).ready e).trans
    (cleared (launch p' q' a' b').ready e).symm

/-- A single edited selector record. Either choice can be followed
by a test of the chosen source, with the same output address. -/
theorem select (p q a b c : Bool) :
    Route (put (snapshot p q a b) 43 c) a b c := by
  let y := put (snapshot p q a b) 43 c
  have g := launch p q a b
  have s : Suffix (read y) 57 (path (word p q a b) c) :=
    g.ready.replay g.packed c
  obtain ⟨r,f,e,_,_⟩ := g.ready.select c
  have h : Listen (read y) 0 far near 0 := r.visit.1
  have u : read y 57=c := e
  have src : Source (read y) a b c := by
    obtain ⟨_,_,_,_,_,_,_,ha,hd,hb⟩ := check p q a b
    cases c
    · exact sourceA h u s ha hd
    exact sourceB h u s hb
  exact ⟨by rw [put,if_pos rfl],f,e,src,sourceResult src⟩

theorem autonomous (p q a b : Bool) :
    Route (snapshot p q a b) a b (nor p q) := by
  have g := select p q a b (nor p q)
  have e : put (snapshot p q a b) 43 (nor p q)=snapshot p q a b := by
    funext i
    rw [put]
    split
    · subst i
      exact (launch p q a b).copied.symm
    rfl
  rwa [e] at g

end Rule30.Quad.Shuttle.Join
