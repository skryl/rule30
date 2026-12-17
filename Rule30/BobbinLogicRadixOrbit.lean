import Rule30.BobbinLogicRadixBasis

/-! A nonzero jump and a nonzero mass imply a complete orbit on the
first two cursors. Any history can consequently be carried to one
of the five ports 00j. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (jump weight Match)
set_option Elab.async false

def Good (w : Tape) := jump w≠0 ∧ weight w≠0

theorem good {w : Tape} {i : Mode} (h : Match w (base i)) : Good w := by
  obtain ⟨p,q⟩ := base.valid i
  exact ⟨by rw [h.1,p];decide,by rw [h.2];exact q⟩

variable {w : Tape}

theorem second (h : Good w) (i : Digit) :
    jump (Branch.sec (rep w 5) i)=weight w := by
  unfold jump Branch.sec weight
  have p : Affine.totalOf Affine.jump w≠0 := h.1
  rw [Affine.turnsFive,(Affine.sumFive ..).2,if_neg p]

theorem fiveMove (h : Good w) (i j : Digit) :
    act (rep w 5) [i,j]=[i,j+weight w] := by
  rw [Action.rep.first]
  change i::[(send j (Branch.sec (rep w 5) i)).write]=_
  have q := second h i
  unfold jump at q
  rw [Affine.endAt,q]

theorem returns (h : Good w) (i j : Digit) (m : Nat)
    (f : act (rep w m) [i,j]=[i,j]) : 25∣m := by
  have a := Branch.cancel w [i,j]
  rw [show Branch.rank [i,j].length=2 by simp [Branch.rank]] at a
  have b : act (rep w 5) [i,j]≠[i,j] := by
    rw [fiveMove h]
    have r := (show ∀x y : Digit,y≠0 → x+y≠x by decide) j (weight w) h.2
    exact fun e => r (List.cons.inj (List.cons.inj e).2).1
  exact Branch.divisible 1 m a b f

theorem reachFirst (w : Tape) (p q : Digit) (a : jump w≠0) :
    ∃r : Nat,act (rep w r) [p]=[q] := by
  have e : ∃u : Digit,p+u*jump w=q :=
    ⟨(q-p)*jump w*jump w*jump w,
      (show ∀x y d : Digit,d≠0 → x+(y-x)*d*d*d*d=y by decide) p q _ a⟩
  obtain ⟨u,d⟩ := e
  refine ⟨u.val,?_⟩
  change [(send p (rep w u.val)).write]=_
  rw [Affine.endAt]
  change [p+jump (rep w u.val)]=_
  rw [jumpCopies,show phase u.val=u from (show ∀v : Digit,phase v.val=v by decide) _,d]

theorem reachPair (h : Good w) (i j : Digit) :
    ∃r,act (rep w r) [i,j]=[0,0] := by
  obtain ⟨r,u⟩ := reachFirst w i 0 h.1
  let v := Branch.sec (rep w 5) 0
  have a : jump v≠0 := by rw [show v=_ from rfl,second h];exact h.2
  let y := (send j (Branch.sec (rep w r) i)).write
  obtain ⟨s,b⟩ := reachFirst v y 0 a
  have z : Drift.Sends [0] (rep (rep w 5) s) [0] (rep v s) :=
    Affine.multiply (Action.rep.first w 0 []) s
  have e : act (rep w r) [i,j]=[0,y] := by
    change act (rep w r) ([i]++[j])=_
    rw [Action.extend,u];rfl
  refine ⟨r+5*s,?_⟩
  rw [Action.rep.add,Action.append,e,Action.rep.mul]
  change act (rep (rep w 5) s) ([0]++[y])=_
  rw [Action.extend,z.1,z.2,b];rfl

theorem carry (h : Good w) (i j k : Digit) (s : Tape) :
    ∃r b t,act (rep w r) (i::j::k::s)=port b++t ∧ t.length=s.length := by
  obtain ⟨r,a⟩ := reachPair h i j
  let v := below (rep w r) [i,j]
  refine ⟨r,(send k v).write,act (send k v).ones s,?_,Action.length ..⟩
  change act (rep w r) ([i,j]++k::s)=_
  rw [Action.extend,a];rfl

theorem commute (w s : Tape) (m r : Nat) :
    act (rep w m) (act (rep w r) s)=act (rep w r) (act (rep w m) s) := by
  rw [←Action.append,←Action.rep.add,Nat.add_comm,Action.rep.add,Action.append]

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
