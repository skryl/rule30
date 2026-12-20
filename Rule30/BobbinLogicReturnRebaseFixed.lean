import Rule30.BobbinLogicReturnRebaseOffset
import Rule30.BobbinLogicReturnRebasePrefix

/-! A fixed-width controller that always leaves the same cursor has
no positive bounded-time affine return on the quotient unit, in four
of the five phases. A large population hides its own effects long
enough for the short incompatible prefix to persist. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
open Action (rep act below)
open Calls.Tail.Resonance (invisible)
set_option Elab.async false

def Quiet (q : Digit) (v : Tape) (t : Nat) :=
  act v (clock q t)=clock q t ∧ (below v (clock q t)).length=v.length

theorem group (q : Digit) (n : Nat) :
    send q (rep unit (5*n))=⟨q,rep (bulk q) n⟩ := by
  have s (p : Digit) : (send p (rep unit 5)).write=p := by decide +revert +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,rep.add,send.append,s,ih]
    rfl

variable {p : Digit} {c : Tape}

theorem population (n : Nat) :
    Offset.row p c unit (5*n) =
      ⟨(send p c).write,(send p c).ones ++ rep (bulk (send p c).write) n⟩ := by
  change send p (c ++ rep unit (5*n))=_
  rw [send.append,group]
  rfl

theorem lead {n : Nat} (h : 5≤n) :
    ∃u,(Offset.row p c unit n).ones =
      (send p c).ones ++ (bulk (send p c).write ++ u) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  change ∃u,(send p (c ++ rep unit (5+d))).ones=_
  rw [rep.add,send.append]
  change ∃u,_ ++ (send _ (_++_)).ones=_
  rw [send.append]
  exact ⟨_,rfl⟩

theorem shield {q : Digit} {v : Tape} {k t : Nat}
    (e : Quiet q v t) (l : t≤3*k/2) :
    turns ⟨q,v ++ rep (bulk q) (5^k)⟩ t =
      ⟨q,below v (clock q t) ++ below (rep (bulk q) (5^k)) (clock q t)⟩ := by
  have d : (clock q t).length=t := List.length_replicate
  have a : q::act (v ++ rep (bulk q) (5^k)) (clock q t)=clock q t ++ [q] := by
    rw [Action.append,e.1,invisible _ _ _ (by rw [d]; exact l)]
    exact (List.replicate_succ (a:=q) (n:=t)).symm.trans List.replicate_succ'
  have g := Fifo.Scale.closes a
  rw [d,Action.below.product,e.1] at g
  exact g

theorem obstruct {n t k : Nat}
    (e : Quiet (send p c).write (send p c).ones t) (q : (send p c).write≠3)
    (a : 0<t) (l : t≤3*k/2) (h : 5≤n) :
    turns (Offset.row p c unit (5*5^k)) t ≠ Offset.row p c unit n := by
  intro g
  obtain ⟨u,z⟩ := lead (p:=p) (c:=c) h
  have b := congrArg State.ones g
  rw [population,shield e l,z] at b
  have y := List.append_inj_right b e.2
  obtain ⟨r,x⟩ := Nat.exists_eq_add_of_le (show 1≤5^k from Nat.pow_pos (by decide))
  rw [x,rep.add,show rep (bulk (send p c).write) 1=bulk (send p c).write by
    rw [rep,rep,List.append_nil],Action.below.product] at y
  cases t with
  | zero => contradiction
  | succ t => exact incompatible (send p c).write q t _ u y

theorem noUpdate {m d budget : Nat}
    (e : ∀t, Quiet (send p c).write (send p c).ones t)
    (q : (send p c).write≠3) (a : 0<m) :
    ¬Offset.Updates p c unit m d budget := by
  intro h
  obtain ⟨t,b,l,f⟩ := h (5^(budget+1))
  have z : 5≤5^(budget+1) := by
    rw [Nat.pow_succ]
    have := Nat.pow_pos (n:=budget) (by decide : 0<5)
    omega
  have u := Nat.le_mul_of_pos_left (5^(budget+1)) a
  exact obstruct (e t) q b (by omega) (by omega) f

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
