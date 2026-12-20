import Rule30.BobbinLogicReturnRebaseFixed
import Rule30.BobbinLogicMask

/-! A two-sweep controller certificate suffices for the constant-clock
obstruction. A completely empty normalized controller is also ruled out
at the remaining cursor by following the five-copy row itself. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
open Action (act below rep)
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 12000

def Two (q : Digit) (v : Tape) :=
  ∃w,send q v=⟨q,w⟩ ∧ send q w=⟨q,v⟩ ∧ w.length=v.length

theorem stable {q : Digit} {v : Tape} (h : Two q v) (t : Nat) : Quiet q v t := by
  induction t generalizing v with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨w,e,g,k⟩ := h
    have z := ih (v:=w) ⟨v,g,e,k.symm⟩
    rw [Quiet,clock,List.replicate_succ,act,below,e]
    exact ⟨congrArg (List.cons q) z.1,z.2.trans k⟩

def vacant := State.mk 3 (bulk 3)

theorem transient (i : Fin 18) :
    ((turns vacant (i.val+1)).ones.take 2)≠[4,4] := by
  rw [←Reel.applyFast_ok]
  decide +revert +kernel

theorem launch : turns vacant 19=⟨4,[1,2,4]⟩ := by
  rw [←Reel.applyFast_ok]
  decide +kernel

theorem safe (w : Tape) (a : 3 ∉ w) :
    (send 4 w).write=4 ∧ 3 ∉ (send 4 w).ones := by
  induction w with
  | nil => exact ⟨rfl,by decide⟩
  | cons d w ih =>
    have e : 3≠d := fun h => a (List.mem_cons.mpr (.inl h))
    have f : 3 ∉ w := fun h => a (List.mem_cons.mpr (.inr h))
    have j : ∀i : Digit, 3≠i → next 4 i=4 ∧ 3 ∉ put 4 i := by decide
    obtain ⟨g,l⟩ := j _ e
    rw [send.cons,g,pre]
    exact ⟨(ih f).1,by simp [l,(ih f).2]⟩

theorem remains (i : Nat) :
    ∃w, turns vacant (19+i)=⟨4,1::w⟩ ∧ 3 ∉ w := by
  induction i with
  | zero => exact ⟨[2,4],launch,by decide⟩
  | succ i ih =>
    obtain ⟨w,e,f⟩ := ih
    have g := safe w f
    refine ⟨(send 4 w).ones,?_,g.2⟩
    rw [Nat.add_succ,turns,e]
    change send 4 (1::w)=_
    rw [send.cons,show next 4 1=4 by rfl,pre,g.1]
    rfl

theorem forbids {p : Digit} {c : Tape} {m d budget : Nat}
    (e : Two (send p c).write (send p c).ones)
    (q : (send p c).write≠3) (a : 0<m) :
    ¬Offset.Updates p c unit m d budget :=
  noUpdate (stable e) q a

theorem never (t : Nat) (b : 0<t) : ((turns vacant t).ones.take 2)≠[4,4] := by
  by_cases k : t<19
  · have z := transient ⟨t-1,by omega⟩
    change ((turns vacant (t-1+1)).ones.take 2)≠[4,4] at z
    rw [Nat.sub_add_cancel b] at z
    exact z
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
  obtain ⟨w,j,_⟩ := remains i
  intro h
  have y := (congrArg (fun z : State => z.ones.take 2) j.symm).trans h
  change (1::w).take 2=_ at y
  rw [List.take_succ_cons] at y
  exact (by decide : (1 : Digit)≠4) (List.cons.inj y).1


theorem initialFour {p : Digit} {c : Tape}
    (e : (send p c).ones=[]) (q : (send p c).write=3) (n : Nat) :
    (Offset.row p c unit (n+1)).ones.take 2=[4,4] := by
  change (send p (c++rep unit (n+1))).ones.take 2=[4,4]
  rw [rep,send.append,q,e]
  change (send 3 (unit++rep unit n)).ones.take 2=[4,4]
  rw [send.append]
  rfl

theorem noVacant {p : Digit} {c : Tape} {m d budget : Nat}
    (e : (send p c).ones=[]) (q : (send p c).write=3) (a : 0<m) :
    ¬Offset.Updates p c unit m d budget := by
  intro h
  obtain ⟨t,b,_,g⟩ := h 1
  rw [population,q,e] at g
  have z : rep (bulk 3) 1=bulk 3 := by rw [rep,rep,List.append_nil]
  rw [z,List.nil_append] at g
  obtain ⟨r,f⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d+m*1≠0)
  rw [f] at g
  exact never t b ((congrArg (fun z : State => z.ones.take 2) g).trans (initialFour e q r))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
