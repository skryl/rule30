import Rule30.WatchHeadCanalStemPair

/-! A full alternating extension physically occupies the
upper field. With one final zero, the first mark is late.
With an aligned endpoint the tape grows forever instead. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)

def blocks := many (label true true)
def odd (m : Nat) := blocks (m+1)++[false]
def even (m : Nat) := blocks (m+2)
def total (m n : Nat) := m+2+(m+1)*n

theorem alternating (i : Nat) : blocks i=pairs (2*i) := by
  induction i with
  | zero => rfl
  | succ i h =>
    change label true true++blocks i=_
    rw [h,Nat.mul_succ]
    rfl

theorem oddData (m : Nat) : odd m=data (2*m+1) 1 := by
  rw [odd,alternating,Nat.mul_succ]
  rfl

theorem evenData (m : Nat) : even m=data (2*m+3) 0 := by
  rw [even,alternating,show 2*(m+2)=2*m+3+1 by omega,data,List.replicate_zero,List.append_nil]

variable (p : Nat)

theorem oddShape (m : Nat) : Fast.shape (prog p (odd m))= [0,2*p+1,4*m+5,0] := by
  rw [shape,oddData,size,show 2*(2*m+1)+2+1=4*m+5 by omega]

theorem evenShape (m : Nat) : Fast.shape (prog p (even m))= [0,2*p+1,4*m+8,0] := by
  rw [shape,evenData,size,show 2*(2*m+3)+2+0=4*m+8 by omega]

theorem oddBatch (m : Nat) (a : Bool) :
    let v := odd m
    let rest := blocks m++([false]++many v m)
    Batch (source p v a false true) (date m) (onThree p v (true::(rest++(true::pairs p)))) := by
  intro v rest
  have q := (start p v a).chain (multiple p v [false] true true (m+1))
  change Batch _ _ (onThree p v (false::many v (m+1))) at q
  have e : many v (m+1)=label true true++rest := by
    show ((label true true++blocks m)++[false])++many v m=_
    rw [List.append_assoc,List.append_assoc]
  rw [e] at q
  rw [show date m=3+4*(m+1)+4 by unfold date;omega]
  exact q.chain (lastFour p v rest)

theorem oddLate (m : Nat) (a : Bool) :
    let v := odd m
    (goal p v).marked (current p v a false true (date m)) ∧
    ∀ i<date m, ¬(goal p v).marked (current p v a false true i) :=
  (oddBatch p m a).found ⟨rfl,rfl⟩

theorem growing (m n : Nat) (a : Bool) :
    let v := even m
    Batch (source p v a false true) (3+4*n) (onThree p v (blocks (total m n))) := by
  intro v
  induction n with
  | zero => exact start p v a
  | succ n ih =>
    let r := m+1+(m+1)*n
    rw [show total m n=r+1 by unfold r total;omega] at ih
    have q := ih.chain (four p v (blocks r) true true)
    change Batch _ _ (onThree p v (blocks r++blocks (m+2))) at q
    rw [show blocks r++blocks (m+2)=blocks (total m (n+1)) by
      unfold blocks; rw [join,show r+(m+2)=total m (n+1) by unfold r total;rw [Nat.mul_succ];omega]] at q
    rw [show 3+4*(n+1)=3+4*n+4 by omega]
    exact q

theorem grows (m n : Nat) (a : Bool) :
    let v := even m
    (current p v a false true (3+4*n)).tape.length=4*total m n := by
  intro v
  rw [current,(growing p m n a).endAt]
  change (blocks (total m n)).length=_
  rw [alternating,length];omega

theorem endless (m : Nat) (a : Bool) (i : Nat) :
    let v := even m
    ¬CTS.halted (current p v a false true i) ∧ ¬(goal p v).marked (current p v a false true i) :=
  (growing p m i a).live i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
