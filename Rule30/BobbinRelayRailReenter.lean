import Rule30.BobbinRelayRailReplace

/-!
Any historical OR record can redirect both operands of the next fresh
write. The tested contact is offset 16 in the replayed register. Its
ordinary value is the OR of the two payload bits. It is distinct from
the neighboring one-tick gate demonstration.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
open RingScan
set_option Elab.async false

def invert (p : Pair) : Pair := (!p.1,!p.2)
def negated (r : Bits) : Bits := (!r.1,!r.2.1,r.2.2)
def depth (n : Nat) := 14*n+5
def readAt (n i : Nat) := Recall.atDepth (depth n) (mark i)
def contact (n i : Nat) := Recall.atSite (depth n) (mark i)
def changed (p : Pair) (f : Frames) (n i : Nat) :=
  Recall.change (source p f) (depth n) (mark i)

theorem cumulative (p : Pair) (f : Frames) (j : Nat) :
    sum (invert p) f j=invert (sum p f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e (s : Pair) (u : Input) : add (invert s) u=invert (add s u) := by
      rcases s with ⟨a,b⟩
      rcases u with ⟨x,y,c⟩
      decide +revert +kernel
    rw [sum,sum,ih,e]

theorem triples (p : Pair) (f : Frames) (j : Nat) :
    record (invert p) f j=negated (record p f j) := by
  rw [record,cumulative];rfl

theorem depositedState (p : Pair) (f : Frames) (i : Nat) :
    value (encode p) (program f) (mark i)=
      act (op (f i)) (eval (pre (f i)) (encode (sum p f i))) := by
  have e := continuation' (14*i+5)
  rw [beforeWrite,aligned f i 5 (by decide)] at e
  exact e
where
  continuation' (j : Nat) :
      value (encode p) (program f) (j+1)=
        act (program f j) (value (encode p) (program f) j) := by
    rw [value,update,Nat.zero_add];rfl

theorem orTable (p : Pair) (u : Input) (h : op u=false) :
    let a := act (op u) (eval (pre u) (encode p))
    (bits a).2.2=((add p u).1 || (add p u).2) ∧
    redirect a=act (op u) (eval (pre u) (encode (invert p))) := by
  rcases p with ⟨a,b⟩
  rcases u with ⟨x,y,c⟩
  change c=false at h
  subst c
  decide +revert +kernel

theorem interval {n i : Nat} (l : i<n) :
    readAt n i=time (depth n)+(42*(n-1-i)+39) ∧ readAt n i<write n := by
  have h := Recall.order (L:=depth n) (j:=mark i) (by unfold depth mark;omega)
  rw [show 3*(depth n-mark i)=42*(n-1-i)+39 by unfold depth mark;omega] at h
  exact h

theorem signal (p : Pair) (f : Frames) {n i : Nat} (l : i<n) (h : op (f i)=false) :
    run (source p f) (readAt n i) (contact n i)=
      ((record p f i).1 || (record p f i).2.1) := by
  have r := Recall.raw (encode p) (program f)
    (L:=depth n) (j:=mark i) (by unfold depth mark;omega)
  rw [depositedState] at r
  exact r.trans (orTable (sum p f i) (f i) h).1

theorem only (p : Pair) (f : Frames) (n i : Nat) (k : Int) :
    changed p f n i k≠run (source p f) (readAt n i) k ↔ k=contact n i :=
  Recall.single _ _ _ _

theorem fresh (p : Pair) (f : Frames) {n i : Nat} (l : i<n) (h : op (f i)=false) :
    cells (changed p f n i) (write n-readAt n i) (write n) (ray f n)=
      negated (record p f n) := by
  have eq : redirect (value (encode p) (program f) (mark i))=
      value (encode (invert p)) (program f) (mark i) := by
    rw [depositedState,depositedState,cumulative]
    exact (orTable _ _ h).2
  have e (k : Nat) (hk : k≤2) :
      run (changed p f n i) (write n-readAt n i) (↑(write n)-↑(ray f n+k : Nat))=
      run (source (invert p) f) (write n) (↑(write n)-↑(ray f n+k : Nat)) := by
    rw [ray,Nat.add_assoc]
    exact Recall.sameFresh (L:=depth n) (j:=mark i) (by unfold depth mark;omega)
      eq (off (op (f n))+k) (by unfold off;split <;> omega)
  rw [←triples,←original]
  exact Prod.ext (e 0 (by decide)) (Prod.ext (e 1 (by decide)) (e 2 (by decide)))

theorem reenters (p : Pair) (f : Frames) {n i : Nat} (l : i<n) (h : op (f i)=false) :
    let old := run (source p f) (readAt n i) (contact n i)
    let new := cells (source p f) (write n) (write n) (ray f n)
    readAt n i<write n ∧ old=((record p f i).1 || (record p f i).2.1) ∧
    cells (changed p f n i) (write n-readAt n i) (write n) (ray f n)=negated new ∧
    result (changed p f n i) (write n-readAt n i) (write n) (ray f n)=gate (negated new) := by
  dsimp only
  rw [consumes,fresh p f l h,original]
  exact ⟨(interval l).2,signal p f l h,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
