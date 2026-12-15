import Rule30.TwoReachPairObserve

/-!
The two parities and slot index determine the label and exact
counter changes for both instructions. This observer integrates
the signed changes from the known initial operands. Its lookup
never requires the full current counters to test a branch.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table Label)

variable {m : Nat}

def observed (q : Label m) (x : Row) (i : Nat) :=
  toy m (field q x i) (parity q x i)

def history (p : Table m) (s : State m) (x : Row) : Nat → State m
  | 0 => s
  | i+1 =>
    let u := observed s.pc x i
    extend (history p s x i) u (twice p u)

def read (p : Table m) (s : State m) (x : Row) (n : Nat) :=
  let t := history p s x (n/2)
  let u := observed s.pc x (n/2)
  if n%2=1 then extend t u (step p u) else t

def label (p : Table m) (q : Label m) (x : Row) (n : Nat) :=
  let u := observed q x (n/2)
  if n%2=1 then (step p u).pc else u.pc

theorem measured (p : Table m) (s : State m) (i : Nat) :
    Agree 2 (observed s.pc (input p s) i) (atStart p s i) := by
  rw [observed,found,carried,aim]
  exact enough _

theorem integrated (p : Table m) (s : State m) (i : Nat) :
    history p s (input p s) i=atStart p s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := pair p (measured p s i)
    rw [history,ih,extend_eq a.1 a.2,atStart,atStart,advance]

theorem full (p : Table m) (s : State m) (n : Nat) :
    read p s (input p s) n=source p s n := by
  unfold read
  dsimp only
  rw [integrated]
  split
  · have a := (measured p s (n/2)).advance p
    rw [extend_eq a.1 a.2,atStart,←forward,show 2*(n/2)+1=n by omega]
  rw [atStart,show 2*(n/2)=n by omega]

theorem control (p : Table m) (s : State m) (n : Nat) :
    label p s.pc (input p s) n=(source p s n).pc := by
  unfold label
  dsimp only
  have a := measured p s (n/2)
  split
  · rw [(a.advance p).1.label,atStart,←forward,show 2*(n/2)+1=n by omega]
  rw [a.label,atStart,show 2*(n/2)=n by omega]

theorem halt (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ n, p (label p s.pc (input p s) n)=.halt := by
  simp only [control,source,Halts,stopped]

def patch (p : Table m) (s : State m) (n : Nat) :=
  Register.patch (program p s) (low s) (base m n)

theorem support (p : Table m) (s : State m) (n : Nat) (j : Int)
    (a : j< -19*(count s.pc (base m n):Int) ∨ 8≤j) :
    patch p s n j=false := by
  apply Register.exterior
  rw [schedule];omega

theorem cells (p : Table m) (s : State m) {j n : Nat} (a : j≤base m n)
    {z : Int} (h : 0≤z) :
    sample s.pc (patch p s n) j z=sample s.pc (input p s) j z := by
  rw [observe,sample,←schedule p s j]
  exact Register.actual _ _ a z h

private theorem lookup {f g : Nat → Bool} (l : List Nat)
    (h : ∀ i ∈ l, f i=g i) : l.find? f=l.find? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.find?_cons,List.find?_cons,h i (by simp),ih (fun j v => h _ (by simp [v]))]

theorem finite (p : Table m) (s : State m) {i n : Nat} (a : i<n) :
    observed s.pc (patch p s n) i=observed s.pc (input p s) i := by
  have b : base m (i+1)≤base m n := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
  rw [base_step] at b
  have pulseEq (k : Nat) (h : k<fields m) :
      pulse s.pc (patch p s n) i k=pulse s.pc (input p s) i k := by
    rw [pulse,pulse,cells p s (by unfold place;omega) (by decide : (0:Int)≤7),
      cells p s (by unfold place;omega) (by decide : (0:Int)≤7)]
  have f : field s.pc (patch p s n) i=field s.pc (input p s) i := by
    unfold field
    congr 1
    apply lookup
    intro k h
    exact pulseEq k (List.mem_range.mp h)
  rw [observed,observed,f,parity,parity]
  congr 1
  apply Fin.ext
  simp only [Register.decode,cells p s (show base m i≤base m n by omega)
    (by decide : (0:Int)≤7),cells p s (show base m i≤base m n by omega) (by decide : (0:Int)≤4)]

theorem finite_read (p : Table m) (s : State m) {j n : Nat} (a : j<2*n) :
    read p s (patch p s n) j=source p s j := by
  have h (i : Nat) (u : i≤n) : history p s (patch p s n) i=history p s (input p s) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [history,history,finite p s u,ih (by omega)]
  rw [←full p s j,read,read,finite p s (by omega : j/2<n),h _ (by omega)]

end Rule30.Two.Reach.Pair
