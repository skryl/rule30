import Rule30.BobbinLogicBranchCycle

/-! One application below port 002 can be replaced by a prescribed
action of the same signature. The parent word has that signature again.
This yields witnesses at every finite depth by iteration. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act below rep)
set_option Elab.async false

variable {n : Nat} {c u : Tape}

theorem firstOnly (p : Node n port c u) (s : Tape) (l : s.length=n)
    (k : Nat) (time : k<25) :
    act (rep (u++base) (k+1)) (port++s) =
      act (rep base (k+1)) (port++act c s) := by
  induction k with
  | zero =>
    have r (w : Tape) : rep w 1=w := by simp [rep]
    rw [r,r,Action.append,p _ _ rfl l,if_pos rfl]
  | succ k ih =>
    rw [Action.rep.back,Action.rep.back base (k+1),Action.append,Action.append (rep base (k+1)),
        ih (by omega)]
    rw [Action.append,Action.extend (rep base (k+1)) port]
    have a : act (rep base (k+1)) port≠port := visit ⟨k,by omega⟩
    rw [p _ _ (Action.length ..) (by rw [Action.length,Action.length,l]),if_neg a]

def Relay (n : Nat) (w v : Tape) :=
  ∀s : Tape,s.length=n →
    act (rep w 25) (port++s)=port++act v s

theorem relay (n : Nat) (v : Tape) (h : Match v base) :
    ∃w, Match w base ∧ Relay n w v := by
  have m := matchValid 0
  obtain ⟨c,u,y,p,e⟩ := correctNode n port (below (rep base 25) port) v
    (m.trans signature (m.sym h))
  refine ⟨u++base,m.right y base,?_⟩
  intro s l
  rw [firstOnly p s l 24 (by decide),Action.extend,returnAt,←Action.append,e s l]

theorem Relay.repeat {w v : Tape} (h : Relay n w v) (m : Nat) (s : Tape) (l : s.length=n) :
    act (rep w (25*m)) (port++s)=port++act (rep v m) s := by
  rw [Action.rep.mul]
  induction m with
  | zero => rw [rep,rep,Action.none,Action.none]
  | succ m ih =>
    rw [Action.rep.back,Action.rep.back v m,Action.append,ih,
      h _ ((Action.length ..).trans l),Action.append]

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
