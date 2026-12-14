import Rule30.Quad.ShuttleWatch

/-!
A common physical destination for the two possible transfers.
All times in Result are relative to the second gate, all times in
Route relative to the archive just before the first gate.
-/
namespace Rule30.Quad.Shuttle.Join
open Compact (Suffix)
open Mux (near far)
open Radial (put nor)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

structure Result (x : Row) (v : Bool) : Prop where
  issued : run x 1 29=v
  delivered : run x 45 1=v
  recorded : run x 627 43=v
  reloaded : run x 693 1=v
  controls : run x 1415 57=v
  next : Writable (run x 1415) 0 far near 0 ↔ v=false
  answer : Outcome x 0 near far 0 v

def read (x : Row) := run x 788
def proceed (x : Row) := run x 855
def arriving (x : Row) := proceed (read x)

def Source (x : Row) (a b c : Bool) : Prop :=
  if c then
    ¬Writable x 0 far near 0 ∧
    Live (proceed x) 0 near far 0 ∧
    proceed x 30=(!b) ∧
    ∀ d : Bool, Result (put (proceed x) 30 (!d)) d
  else
    Live x 0 far near 0 ∧
    x 58=a ∧
    ∀ d : Bool, Result (proceed (put x 58 d)) d

structure Route (y : Row) (a b c : Bool) : Prop where
  record : y 43=c
  reload : run y 66 1=c
  carry : run y 788 57=c
  source : Source (read y) a b c
  result : Result (arriving y) (if c then b else a)

variable {x : Row} {a b c : Bool} {w : Nat}

theorem result (h : Listen x 0 near far 0) (v : Bool) (e : nor (x 29) (x 30)=v) :
    Result x v := by
  have z : Outcome x 0 near far 0 (nor (x 29) (x 30)) := h.outcome
  rw [e] at z
  exact ⟨z.emitted,z.held,z.stored,z.restored,z.visible,z.controls,z⟩

def onward (w : Nat) := before near 0 (commit far w)

theorem routed (h : Listen x 0 far near 0) (s : Suffix x 57 w) :
    Listen (proceed x) 0 near far 0 ∧ Suffix (proceed x) 29 (onward w) := by
  have z := h.commit.1.access.1
  have t := h.commit.1.visited (h.completed s)
  rw [←run_add] at z t
  exact ⟨z,t⟩

def rewriteSecond (w : Nat) (b : Bool) := 2*overwrite (w/2) b+w%2

theorem change (s : Suffix x 57 w) (b : Bool) :
    Suffix (put x 58 b) 57 (rewriteSecond w b) := by
  have u : Suffix (put x 58 b) 58 (overwrite (w/2) b) := by
    have k := replaced s.shift b
    rwa [Nat.shiftRight_eq_div_pow] at k
  intro i
  cases i with
  | zero =>
    rw [put,if_neg (by decide),←s 0,Nat.testBit_zero,Nat.testBit_zero,rewriteSecond]
    rw [show (2*overwrite (w/2) b+w%2)%2=w%2 by omega]
  | succ i =>
    have y := u i
    rw [Nat.testBit_succ,rewriteSecond,
      show (2*overwrite (w/2) b+w%2)/2=overwrite (w/2) b by omega,y]
    congr 1
    omega

theorem sourceA (h : Listen x 0 far near 0) (e : x 57=false) (s : Suffix x 57 w)
    (u : w.testBit 1=a) (k : ∀ d, (onward (rewriteSecond w d)).testBit 1=false) :
    Source x a b false := by
  rw [Source,if_neg (by decide)]
  refine ⟨h.live e,(s 1).symm.trans u,?_⟩
  intro d
  have t : Listen (put x 58 d) 0 far near 0 := h.replace d
  have z := (t.commit.1.access.2).trans t.commit.2
  rw [←run_add] at z
  have v : proceed (put x 58 d) 29=(!d) := by
    change proceed (put x 58 d) 29=nor false d
    have r : proceed (put x 58 d) 29=nor (put x 58 d 57) (put x 58 d 58) := z
    rwa [put,if_neg (by decide),put,if_pos rfl,e] at r
  obtain ⟨f,g⟩ := routed t (change s d)
  have p : proceed (put x 58 d) 30=false := (g 1).symm.trans (k d)
  apply result f
  rw [v,p,nor]
  simp

theorem sourceB (h : Listen x 0 far near 0) (e : x 57=true) (s : Suffix x 57 w)
    (k : (onward w).testBit 1=(!b)) : Source x a b true := by
  have z := (h.commit.1.access.2).trans h.commit.2
  rw [←run_add] at z
  have v : proceed x 29=false := by
    have r : proceed x 29=nor (x 57) (x 58) := z
    rw [r,e]
    rfl
  obtain ⟨f,g⟩ := routed h s
  rw [Source,if_pos rfl]
  refine ⟨fun m => by have a : x 57=false := h.writable.mp m;rw [a] at e;contradiction,
    f.live v,(g 1).symm.trans k,?_⟩
  intro d
  have t : Listen (put (proceed x) 30 (!d)) 0 near far 0 := f.replace (!d)
  apply result t
  simp [put,nor,v]

theorem sourceResult (h : Source x a b c) :
    Result (proceed x) (if c then b else a) := by
  cases c with
  | false =>
    rw [Source,if_neg (by decide)] at h
    have e : put x 58 a=x := by
      funext i
      rw [put]
      split
      · subst i;exact h.2.1.symm
      rfl
    have z := h.2.2 a
    rwa [e] at z
  | true =>
    rw [Source,if_pos rfl] at h
    have e : put (proceed x) 30 (!b)=proceed x := by
      funext i
      rw [put]
      split
      · subst i;exact h.2.2.1.symm
      rfl
    have z := h.2.2.2 b
    rwa [e] at z

end Rule30.Quad.Shuttle.Join
