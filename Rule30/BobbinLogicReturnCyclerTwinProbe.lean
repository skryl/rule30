import Rule30.BobbinLogicReturnCyclerTwinScanner

/-! The first output fixes every label of a charged divider.
The candidate parameter is the mass, with no independent limit
on the length of the divider or intermediate words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Energy (mass)
set_option Elab.async false

def rolls (d : Digit) (x : Tape) : Nat → Tape
  | 0 => []
  | n+1 => x++Normal.move d (rolls d x n)

def probe (p : Digit) (s : Tape) (d : Digit) (x : Tape) :=
  let w := rolls d x 5
  act w s=s ∧ send p (below w s)=⟨p+d,x⟩

instance (p : Digit) (s : Tape) (d : Digit) (x : Tape) : Decidable (probe p s d x) := by
  unfold probe;infer_instance

variable {p d : Digit} {s x u : Tape} {m : Nat}

theorem first (u : Tape) (p : Digit) (n : Nat) :
    (send p (rep u n)).ones=rolls (send 0 u).write (send p u).ones n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,send.append,rolls]
    change (send p u).ones++Branch.sec (rep u n) (send p u).write=_
    rw [Action.translate,(show ∀a b : Digit,a+b=b+a by decide) p,Normal.add]
    exact congrArg (fun w => (send p u).ones++Normal.move (send 0 u).write w) ih

theorem five (u : Tape) (p : Digit) : (send p (rep u 5)).write=p := by
  have i : act (rep u 5) [p]=[p] := Action.order u [p] 1 rfl
  rw [act,List.cons.injEq] at i
  exact i.1

theorem probeOf (e : Active 5 (p::s) u) :
    probe p s (send 0 u).write (send p u).ones ∧
      u=below (rolls (send 0 u).write (send p u).ones 5) s := by
  have i := e.2.1
  have j := e.2.2
  rw [act,first,List.cons.injEq] at i
  rw [below,first] at j
  refine ⟨⟨i.2,?_⟩,j.symm⟩
  rw [j,←Action.translate]

theorem ofProbe (b : d≠0) (e : probe p s d x) :
    let v := below (rolls d x 5) s
    Active 5 (p::s) v ∧ (send 0 v).write=d ∧ mass v=x.length := by
  let v := below (rolls d x 5) s
  have a : send p v=⟨p+d,x⟩ := e.2
  have j : (send 0 v).write=d := by
    have r := Action.translate v p
    rw [a] at r
    exact (show ∀p x y : Digit,p+x=p+y → y=x by decide) _ _ _ r
  have h : (send p (rep v 5)).ones=rolls d x 5 := by rw [first,a,j]
  refine ⟨⟨?_,?_,?_⟩,j,?_⟩
  · intro i
    change act v (p::s)=p::s at i
    rw [act,a,List.cons.injEq] at i
    exact b ((show ∀p x : Digit,p+x=p → x=0 by decide) _ _ i.1)
  · change act (rep v 5) (p::s)=_
    rw [act,h,e.1,five]
  · change below (rep v 5) (p::s)=v
    rw [below,h]
  · change mass v=x.length
    rw [←mass.length v p]
    exact congrArg (fun z : State => z.ones.length) a

theorem classify (p : Digit) (s : Tape) (m : Nat) :
    (∃u, Active 5 (p::s) u ∧ (send 0 u).write≠0 ∧ mass u=m) ↔
      ∃ (d : Digit) (x : Tape), d≠0 ∧ x.length=m ∧ probe p s d x := by
  constructor
  · rintro ⟨u,e,c,r⟩
    exact ⟨_,_,c,(mass.length u p).trans r,(probeOf e).1⟩
  · rintro ⟨d,x,b,l,e⟩
    obtain ⟨h,j,q⟩ := ofProbe b e
    exact ⟨_,h,by rw [j];exact b,q.trans l⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
