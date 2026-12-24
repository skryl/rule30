import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearmWord

/-! A single deterministic step on the complete data and packet.
The formula has no dependence on elapsed time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

def revise (e d : Bool) (v : Word) (p : Panel) := middle e d v p 1

private theorem carryOver (e d : Bool) (v : Word) (m n : Nat) :
    store e d v (m+n)=store e (result e d m) (store e d v m) n := by
  have h := addMail (register e d++v) m n
  rw [runningStore,runningStore,runningStore] at h
  have c := congrArg (List.drop 11) h
  exact c

theorem initial (e d : Bool) (v : Word) (p : Panel) : middle e d v p 0=v := by
  have h := assembled e d v p 0
  change v++p.word=middle e d v p 0++p.word at h
  simpa using h.symm

theorem step (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    middle e d v p (m+1)=revise e d (middle e d v p m) (p.series m) := by
  have a := assembled e d v p (m+1)
  have b : result e d (32*m)=d := by
    rw [parity,show 32*m%2=0 by omega];cases e <;> cases d <;> rfl
  rw [Nat.mul_succ,carryOver,b,assembled] at a
  have c := assembled e d (middle e d v p m) (p.series m) 1
  rw [Nat.mul_one] at c
  rw [c] at a
  change revise e d (middle e d v p m) (p.series m)++(p.series (m+1)).word=
    middle e d v p (m+1)++(p.series (m+1)).word at a
  simpa using a.symm

theorem body (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    channel (Rule30.run (start e d v p) (256*m)) (11-128*↑m)
      (middle e d v p m++(p.series m).word) := by
  intro j
  have h := together e d v p m (j+11)
  rw [show -(128*↑m)+↑(j+11:Nat)=(11:Int)-128*↑m+↑j by omega] at h
  exact h

theorem alive (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    let y := Rule30.run (start e d v p) (256*m)
    let o := 11+(↑v.length:Int)+256*↑m
    let q := p.series m
    let b := Rule30.run y 9 (o+12)
    b=q.next.acc ∧ Rule30.run y 256 (o+259)=b ∧
      Rule30.run (Rule30.run y 256) 256 (o+513)=(q.next.carry ^^ (b && q.fire)) ∧
      (middle e d v p m).length=v.length+384*m ∧
      middle e d v p (m+1)=revise e d (middle e d v p m) q := by
  obtain ⟨a,b,c⟩ := repeated (suffix e d v p) m
  exact ⟨a,b,c,length _ _ _ _ _,step _ _ _ _ _⟩

end Rule30.WriteChain.Strip.Head.Train.Rearm
