import Rule30.CopperGuardTwoRun

/-!
The same physical tap, strobe period and elapsed time return the
complement of the generated head for every word of a fixed width.
The mask copies literal bits into selected input blocks. No outcome
of the source calculation is used to choose it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue (launch limit)
open Queue.Mask (blanks tape weight)

def q := Queue.panel prog
def head (n : Nat) := 3*count n
def rank (n : Nat) := head n+1

theorem padAdd (w u : Word) : pad (w++u)=pad w++pad u := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [pad,ih]

theorem padZero (n : Nat) : pad (blanks n)=blanks (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold blanks at *
    rw [Nat.mul_succ,List.replicate_succ,pad,ih,List.replicate_succ,
      List.replicate_succ (n:=2*n)]

theorem padTape (w u : Word) : pad (tape w u)=tape (pad w) u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [tape,padAdd,ih,tape,padSize]
    cases b <;> simp [padZero]

theorem padHigh (w : Word) : true∈pad w ↔ true∈w := by
  induction w with
  | nil => simp [pad]
  | cons b w ih => simp [pad,ih]

theorem clocks (w u : Word) :
    launch 0 (data (tape w u))=launch 0 (data (blanks (w.length*u.length)))+
      (2*weight 8 (pad w))*weight (8^(2*w.length)) u := by
  rw [data,data,Queue.added,Queue.added,limit,limit,padSize,padSize,
    Queue.Mask.size,blanks,List.length_replicate]
  rw [←show blanks (w.length*u.length)=List.replicate (w.length*u.length) false from rfl,
    padTape,Queue.Mask.clocks,padSize,padZero,Nat.mul_assoc 2 w.length]
  omega

theorem space (m h : Nat) : (8^(2*m))^h≤2^rank (m*h) := by
  rw [show (8:Nat)=2^3 from rfl,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold rank head count
  rw [Nat.mul_assoc];omega

def answer (w : Word) := decide (true∉w)

def Responds (m : Nat) (u : Word) (D : Nat) :=
  true∈u ∧ ∀ w : Word, w.length=m →
    q.after (q.deck 0 (data (tape w u))) D (q.tap (rank (m*u.length)))=answer w

theorem choose (m : Nat) (e : 0<m) (floor : Nat → Nat) :
    ∃ u D, floor (m*u.length)≤D ∧ Responds m u D := by
  let Q := 8^(2*m)
  obtain ⟨h,g⟩ := Queue.Mask.isolate Q (2*Q) (Queue.Mask.room _ (by omega))
  let n := m*h
  let z := launch 0 (data (blanks n))+floor n
  obtain ⟨a,d,l,⟨u,k,rfl⟩,p,v⟩ := g q _ z (space m h)
  subst h
  refine ⟨u,floor n+a,by unfold n;omega,(Queue.Mask.positive (Q:=Q) (by unfold Q; exact Nat.pow_pos (by decide)) u).mp l,?_⟩
  intro w b
  rw [Queue.Panel.deck,q.clock,clocks,b,show
      ∀ f, launch 0 (data (blanks (m*u.length)))+f+(floor n+a)=z+a+f by
        intro f;unfold z n;omega]
  have r : true∈pad w ↔ true∈w := padHigh _
  have o := (Queue.Mask.positive (Q:=8) (by decide) (pad w)).trans r
  by_cases x : true∈w
  · have k := Queue.Mask.small (Queue.Mask.included (pad w))
    rw [padSize,b] at k
    rw [answer,decide_eq_false (by simp [x])]
    have k' := o.mpr x
    exact v _ (by omega) (Nat.le_of_lt k)
  have f : weight 8 (pad w)=0 := Nat.eq_zero_of_not_pos (fun c => x (o.mp c))
  rw [f,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,answer,decide_eq_true x]
  exact p

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
