import Rule30.LampStopQuintBridge

/-!
A finite certificate for equal western continuations when an interface
changes width. It compares both the immediate input and the effective
boundary at every inverse step.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile
open Restart (under ladder rewind)
open Birch (sameLadder sameRewind)
open Borrow.Toggle (Word)
open Bridge (edge)

def raw (m n i : Nat) := n.testBit (m-1-i)
def tail (a : Word) (t m n r : Nat) :=
  edge (ladder (a.clock r) (rewind a.clock (r+1) (t-1-r) (raw m n)) m)

def agrees (a b : Word) (t m n k : Nat) :=
  ((List.range m).all fun i =>
    rewind a.clock 0 t (raw m n) i == rewind b.clock 0 t (raw m k) i) &&
  (List.range t).all fun i => tail a t m n i == tail b t m k i

variable {a b : Word} {x y : Row} {v w : Nat → Bool} {p q m n k t : Nat} {j : Int}

private theorem extend (e : edge (ladder p v m)=edge (ladder q w m))
    (s : ∀i,m≤i → v i=w i) (i : Nat) (l : m≤i) :
    ladder p v (i+1)=ladder q w (i+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  induction r with
  | zero =>
    have f (u r : Bool × Bool) (z : Bool) (h : edge u=edge r) :
        Station.prepend u z=Station.prepend r z := by
      simp only [edge,Prod.mk.injEq] at h
      unfold Station.prepend
      rw [h.2,h.1]
    change Station.prepend (ladder p v m) (v m)=Station.prepend (ladder q w m) (w m)
    rw [s _ (by omega)]
    exact f _ _ _ e
  | succ r ih =>
    change Station.prepend (ladder p v (m+r+1)) (v (m+r+1))=
      Station.prepend (ladder q w (m+r+1)) (w (m+r+1))
    rw [ih (by omega),s _ (by omega)]

private theorem boundary (h : ∀i,i<m → v i=raw m n i) (r u : Nat) (l : r+u+1=t) :
    edge (ladder (a.clock r) (rewind a.clock (r+1) u v) m)=tail a t m n r := by
  rw [tail,show t-1-r=u by omega]
  exact congrArg edge (sameLadder _ _ (fun i z => sameRewind _ _ _ _ (fun k f => h k (by omega))))

private theorem synchronized (good : agrees a b t m n k=true)
    (f : ∀i,i<m → v i=raw m n i) (g : ∀i,i<m → w i=raw m k i)
    (s : ∀i,m≤i → v i=w i) (r u : Nat) (l : r+u=t) :
    ∀i,m≤i → rewind a.clock r u v i=rewind b.clock r u w i := by
  induction u generalizing r with
  | zero => exact s
  | succ u ih =>
    have e := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 r
      (List.mem_range.mpr (by omega)))
    intro i z
    rw [rewind,rewind]
    apply congrArg Prod.fst
    apply extend _ (ih (r+1) (by omega)) i z
    rw [boundary f _ _ (t:=t) (by omega),boundary g _ _ (t:=t) (by omega),e]

private theorem matchesRaw (h : Strip x (j-↑m) m n) (i : Nat)
    (l : i<m) : x (j-↑i-1)=raw m n i := by
  rw [raw,←h _ (by omega)]
  congr 1
  omega

theorem link (good : agrees a b t m n k=true)
    (h : Strip x (j-↑m) m n) (u : Strip y (j-↑m) m k)
    (s : ∀i,i<j-↑m → x i=y i) (i : Int) (_l : i<j-↑t) :
    under a.clock j t x i=under b.clock j t y i := by
  rw [under,under]
  by_cases z : (j-↑t-i-1).toNat<m
  · rw [sameRewind (v:=raw m n) _ _ _ _ (fun j u => matchesRaw h _ (by omega)),
      sameRewind (c:=b.clock) (v:=raw m k) _ _ _ (fun j z' => matchesRaw u _ (by omega))]
    exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 _ (List.mem_range.mpr z))
  exact synchronized good (matchesRaw h) (matchesRaw u)
    (fun j z => s _ (by omega)) _ _ (by omega) _ (by omega)

end Rule30.LampStop.Quint.Wire
