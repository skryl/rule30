import Rule30.DoubleRelayWire

/-!
Only two digit programs occur. Zero copies the guarded bit and
two reverses it. Every positive X record is identical. The unary
prefix, a run of positive records, one terminal record, then
neutral padding are determined by the two opening counts.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open OutPort (Digit)

abbrev Tape := List Digit

def body : Nat → Nat → Tape
  | 0,p => [0,2,2]++List.replicate p 0
  | a+1,p => 0::0::2::body a p

def bank (a n p : Nat) : Tape := List.replicate n 2++body a p
def tail : Nat → Nat → Tape
  | 0,p => 2::2::List.replicate p 0
  | a+1,p => 0::bank a 1 p

def flow : Tape → Bool → Bool
  | [],q => q
  | d::ds,q => flow ds (OutPort.sign d q)

def countTwos : Tape → Nat
  | [] => 0
  | d::ds => (if d=2 then 1 else 0)+countTwos ds
def leading : Tape → Nat
  | [] => 0
  | d::ds => if d=2 then leading ds+1 else 0

def parse (ds : Tape) (q : Bool) : Config Label :=
  let u := countTwos ds
  let n := leading ds
  let a := u-n-2
  if n=u then written 0 q
  else if ds.take 3=[0,2,0] then written a q
  else live a q n

variable (a n p : Nat) (q : Bool)

theorem front : bank a (n+1) p=2::bank a n p := by
  rw [bank,bank,List.replicate_succ,List.cons_append]
theorem head : bank a 0 p=0::tail a p := by cases a <;> rfl
theorem next : tail (a+1) p=0::bank a 1 p := rfl

theorem bankLength : (bank a n p).length=n+3*a+3+p := by
  have e (j : Nat) : (body j p).length=3*j+3+p := by
    induction j with
    | zero => simp [body];omega
    | succ j ih => simp [body,ih];omega
  simp [bank,e];omega

theorem tailLength : (tail a p).length=3*a+2+p := by
  have h := bankLength a 0 p
  rw [head,List.length_cons] at h;omega

theorem copy : OutPort.sign 0 q=q := by cases q <;> rfl
theorem invert : OutPort.sign 2 q=(!q) := by cases q <;> rfl

theorem neutral : flow (List.replicate p 0) q=q := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ,flow,copy,ih]

theorem runBody : flow (body a p) q=Layout.flip q a := by
  induction a generalizing q with
  | zero =>
    change flow (0::2::2::List.replicate p 0) q=q
    rw [flow,copy,flow,invert,flow,invert,Bool.not_not,neutral]
  | succ a ih =>
    rw [body,flow,copy,flow,copy,flow,invert,ih,Clock.alternate]

theorem runBank : flow (bank a n p) q=Layout.flip q (n+a) := by
  induction n generalizing q with
  | zero => rw [Nat.zero_add];exact runBody a p q
  | succ n ih => rw [front,flow,invert,ih,Nat.succ_add,Clock.alternate]

theorem runTail : flow (tail a p) q=Layout.flip q a := by
  have h := runBank a 0 p q
  rwa [head,flow,copy,Nat.zero_add] at h

private theorem countZero : countTwos (List.replicate p 0)=0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ,countTwos,if_neg (by decide),ih]

theorem countBody : countTwos (body a p)=a+2 := by
  induction a with
  | zero =>
    change countTwos (0::2::2::List.replicate p 0)=2
    simp [countTwos,countZero]
  | succ a ih => simp [body,countTwos,ih];omega

theorem countBank : countTwos (bank a n p)=n+a+2 ∧ leading (bank a n p)=n := by
  induction n with
  | zero =>
    refine ⟨by rw [Nat.zero_add];exact countBody a p,?_⟩
    rw [head];rfl
  | succ n ih => rw [front];simp [countTwos,leading,ih];omega

theorem countTail : countTwos (tail a p)=a+2 := by
  have h := (countBank a 0 p).1
  simpa [head,countTwos] using h

private theorem ordinary : (bank a n p).take 3≠[0,2,0] := by
  cases n with
  | zero => cases a <;> simp [bank,body]
  | succ n => rw [front];simp

theorem readBank : parse (bank a n p) q=live a q n := by
  rw [parse]
  simp only [(countBank a n p).1,(countBank a n p).2,if_neg (by omega : n≠n+a+2),
    if_neg (ordinary a n p),show n+a+2-n-2=a by omega]

theorem readTail : parse (tail a p) q=written a q := by
  cases a with
  | zero =>
    have h : leading (tail 0 p)=2 := by cases p <;> rfl
    simp only [parse,h,countTail,if_pos rfl,if_true]
  | succ a =>
    have h : leading (tail (a+1) p)=0 := rfl
    have k : (tail (a+1) p).take 3=[0,2,0] := by cases a <;> rfl
    simp only [parse,h,countTail,k,if_pos rfl,if_true,if_neg (by omega : 0≠a+1+2),
      show a+1+2-0-2=a+1 by omega]

end Rule30.Two.Feedback.Five.Watch.Wire
