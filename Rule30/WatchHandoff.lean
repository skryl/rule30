import Rule30.WatchLane

/-!
One-block initial depth. The signed update leaves either zero
blocks or two. An unbounded delay preserves this new depth, and
a common finite controller can now inspect it and the other bit.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Store
open Store.Banks (Tagged)
open Gates (Op result)

theorem shift {t x : Nat} (a : safe t x=true) (k : Nat) :
    safe t (packed k x)=true ∧ go t (packed k x)=packed k (go t x) := by
  obtain ⟨q,e⟩ := (permits (0,x) t).mp a
  have f := scale e k
  refine ⟨(permits (k,x) t).mpr ⟨_,f⟩,?_⟩
  change go t (raw (lift k (0,x)))=packed k (go t (raw (0,x)))
  rw [←endpoint f,←endpoint e]
  exact add_depth _ _ _

variable {x : Nat} {g h : Op} {a b m q : Bool}

theorem pushThrough {t : Nat} (a : safe t x=true) (k : Nat) (cs : List Nat) :
    Gap (launch (hold t cs) (packed k x)) (4*t) (launch cs (packed k (go t x))) := by
  obtain ⟨u,v⟩ := shift a k
  rw [←v,←time]
  exact Replay.execute _ _ _ u

theorem ready (p : present x g h a b) (cs : List Nat) :
    let u := result g a b
    let y := go 30 (begin x u)
    Tagged y (!u) (result h a b) ∧
      Gap (launch (hold 30 cs) (block x)) 120 (launch cs (begin y (!u))) := by
  have s := certified p
  refine ⟨s.last,?_⟩
  have f : block x=packed (!(result g a b)).toNat (begin x (result g a b)) := by
    cases result g a b <;> rfl
  rw [f]
  exact pushThrough s.safe _ _

theorem wait (p : Tagged x m q) (n : Nat) :
    safe (2*n) x=true ∧ Tagged (go (2*n) x) m q := by
  induction n generalizing x with
  | zero => exact ⟨rfl,p⟩
  | succ n ih =>
    have e : Tagged (pass (pass x)) m q := by simpa [pass] using p.step.step
    obtain ⟨u,v⟩ := ih e
    rw [Nat.mul_succ,safe,go,commands,List.replicate_succ,List.replicate_succ,
      Replay.legal,Replay.legal,p.signals.1,p.step.signals.1,sequence,sequence]
    exact ⟨u,v⟩

def start (x n : Nat) (cs : List Nat) :=
  launch (hold 30 (hold (2*n) cs)) (block x)

theorem later (p : present x g h a b) (n : Nat) (cs : List Nat) :
    let u := result g a b
    let y := go (2*n) (go 30 (begin x u))
    Tagged y (!u) (result h a b) ∧
      Gap (start x n cs) (120+8*n) (launch cs (begin y (!u))) := by
  obtain ⟨e,t⟩ := ready p (hold (2*n) cs)
  obtain ⟨u,v⟩ := wait e n
  refine ⟨v,?_⟩
  rw [show 8*n=4*(2*n) by omega]
  exact t.trans (pushThrough u _ cs)

end Rule30.Watched.Control.Edge.Policy
