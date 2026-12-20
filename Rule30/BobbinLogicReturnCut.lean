import Rule30.BobbinLogicTailPulse

/-! A periodic register ending anywhere within one more copy of its unit.
A sweep either keeps the count or divides by five, then may expose an
exact power. Every possible power decomposition gives a valid new cut. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut
open Action (rep)
open Tail.Pulse (profile many)
set_option Elab.async false

def size (u : Tape) : Nat := if (profile u).write=0 then 1 else 5

def ring (p : Digit) (u : Tape) (t n : Nat) : State :=
  ⟨p,rep u n ++ u.take t⟩

def row (p : Digit) (u : Tape) := (send p (rep u (size u))).ones
def fringe (p : Digit) (u : Tape) (t a : Nat) := send p (rep u a ++ u.take t)

theorem pressure (p : Digit) (u : Tape) (h : (profile u).write≠0) :
    row p u=many (profile u) p 5 := by
  rw [row,size,if_neg h,Tail.Pulse.expand]

theorem neutral (p : Digit) (u : Tape) (h : (profile u).write=0) :
    row p u=(send p u).ones := by
  simp [row,size,h,rep]

theorem fixed (p : Digit) (u : Tape) : (send p (rep u (size u))).write=p := by
  unfold size
  split
  next h =>
    rw [show rep u 1=u by simp [rep],Action.translate,show (send 0 u).write=0 from h]
    exact (show ∀d : Digit,d+0=d by decide) p
  next =>
    have e := Action.rep.first u p []
    exact (List.cons.inj e).1

theorem advance (p : Digit) (u : Tape) (t a n : Nat) :
    turn (ring p u t (size u*n+a)) =
      ⟨(fringe p u t a).write,rep (row p u) n ++ (fringe p u t a).ones⟩ := by
  induction n with
  | zero => simp [ring,turn,fringe,rep]
  | succ n ih =>
    change send p (rep u _ ++ u.take t)=_
    have e : size u*(n+1)+a=size u+(size u*n+a) := by rw [Nat.mul_succ];omega
    rw [e,Action.rep.add,List.append_assoc,send.append,fixed]
    change pre _ (turn (ring _ _ _ _))=_
    rw [ih,rep,List.append_assoc];rfl

theorem subword (p : Digit) (u : Tape) (t a : Nat) (ha : a<size u) :
    ∃w,(fringe p u t a).ones ++ w = row p u := by
  let k := size u-(a+1)
  have d : size u=a+(1+k) := by unfold k;omega
  have e : rep u (size u)=(rep u a ++ u.take t) ++ (u.drop t ++ rep u k) := by
    rw [d,Action.rep.add,Nat.add_comm 1,rep,List.append_assoc,
        ←List.append_assoc (u.take t),List.take_append_drop]
  rw [row,e,send.append]
  exact ⟨_,rfl⟩

theorem cutInside {z w v : Tape} {k : Nat} (h : z ++ w=rep v k) (hv : 0<v.length) :
    z=rep v (z.length/v.length) ++ v.take (z.length%v.length) := by
  have len (n : Nat) : (rep v n).length=v.length*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
  have bound := congrArg List.length h
  rw [List.length_append,len,Nat.mul_comm] at bound
  let q := z.length/v.length
  have lt : q<k+1 := by
    rw [show q=z.length/v.length from rfl,Nat.div_lt_iff_lt_mul hv,Nat.succ_mul];omega
  obtain ⟨r,f⟩ : ∃r,k+1=q+(r+1) := ⟨k-q,by omega⟩
  have t : ((z++w)++v).take z.length=z := by rw [List.append_assoc,List.take_left]
  have e : z.length=(rep v q).length+z.length%v.length := by
    rw [len];exact (Nat.div_add_mod _ _).symm
  rw [h,←Action.rep.back,f,Action.rep.add,e,List.take_append,rep,
    List.take_append_of_le_length (Nat.le_of_lt (Nat.mod_lt _ hv))] at t
  exact t.symm

theorem recut (p : Digit) (u : Tape) (t a n : Nat) (ha : a<size u)
    {v : Tape} {k : Nat} (eq : row p u=rep v k) (hv : 0<v.length) :
    turn (ring p u t (size u*n+a)) =
      ring (fringe p u t a).write v ((fringe p u t a).ones.length%v.length)
        (k*n+(fringe p u t a).ones.length/v.length) := by
  obtain ⟨w,f⟩ := subword p u t a ha
  rw [advance,ring,eq,Action.rep.add,Action.rep.mul,List.append_assoc,
    ←cutInside (f.trans eq) hv]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut
