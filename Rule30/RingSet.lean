import Rule30.RingSignal

/-!
Each doubling has a literal control site j. The old cells j,j+1 read
10 in both phases. Replacing 10 by 00 sets the next phase to one
regardless of the incoming phase. Leaving the pair intact transmits
the incoming phase. The same control recurs every two revolutions.
-/
namespace Rule30.RingScan
open Carry

variable {n i j : Nat}

variable {s : Source}

noncomputable def Source.phase (s : Source) (n i : Nat) (u : Bool) :=
  state (s.tape n) (i+if u then s.size n else 0)

theorem phase_step (h : s.edge n≤i) (u : Bool) :
    s.phase n (i+1) u=(s.phase n i u).next (s.tape n i) := by
  cases u with
  | false => rfl
  | true =>
    change state (s.tape n) (i+1+s.size n)=_
    rw [show i+1+s.size n=i+s.size n+1 by omega,state,(ring s n).stable _ h]
    rfl

theorem phase_period (d : s.Doubles n) (h : s.edge (n+1)+2≤i) (u : Bool) :
    s.phase n (i+2*s.size n) u=s.phase n i u := by
  let k := i+(if u then s.size n else 0)-2
  have e : k+2=i+(if u then s.size n else 0) := by unfold k;omega
  have ge : s.edge (n+1)≤k := by unfold k;omega
  have f := coincides d
  rw [issue] at f
  unfold Source.phase
  rw [← e,show i+2*s.size n+(if u then s.size n else 0)=k+2*s.size n+2 by omega,
    two_bits,two_bits,show k+2*s.size n+1=k+1+2*s.size n by omega,
    f _ ge,f _ (by omega)]

structure Source.Trigger (s : Source) (n j : Nat) : Prop where
  one : s.tape n j=true
  zero : s.tape n (j+1)=false
  base : s.phase n j false=warm
  other : s.phase n j true=hot

theorem Source.Trigger.again (t : s.Trigger n j) (d : s.Doubles n) (ge : s.edge (n+1)+2≤j) :
    s.Trigger n (j+2*s.size n) := by
  have h := (ring s n).stable.multiple 2
  rw [Nat.mul_comm (s.size n) 2] at h
  have a := far (s:=s) n
  refine ⟨(h _ (by omega)).trans t.one,?_,(phase_period d ge false).trans t.base,
      (phase_period d ge true).trans t.other⟩
  rw [show j+2*s.size n+1=j+1+2*s.size n by omega,h _ (by omega),t.zero]

theorem Source.Trigger.output (t : s.Trigger n j) (ge : s.edge n≤j) (u v : Bool) :
    (((s.phase n j u).next (!v)).next false)=s.phase n (j+2) (u || v) ∧
    (s.phase n (j+2) u).bit=u := by
  rw [phase_step (s:=s) (i:=j+1) (by omega),phase_step ge,phase_step (s:=s) (i:=j+1) (by omega),
    phase_step ge,t.one,t.zero]
  cases u <;> cases v <;> simp [t.base,t.other] <;> decide

private def arm : Carry → Carry → Prop
  | hot, cold | warm, hot | cold, warm => True
  | _,_ => False

private theorem walk (q r : Carry) (x : Bool) (h : arm q r)
    (ne : q.next x≠r.next x) :
    arm (q.next x) (r.next x) ∨ (q=cold ∧ r=warm ∧ x=false) := by
  cases q <;> cases r <;> cases x <;> simp [arm,Carry.next] at *

private theorem incoming (q r : Carry) (x : Bool)
    (a : q.next x=cold) (b : r.next x=warm) : q=warm ∧ r=hot ∧ x=true := by
  cases q <;> cases r <;> cases x <;> simp [Carry.next] at *

private theorem reach (d : s.Doubles n) (ge : s.edge n≤i)
    (a : s.phase n i false=hot) (b : s.phase n i true=cold) (k : Nat) :
    arm (s.phase n (i+k) false) (s.phase n (i+k) true) ∨
    ∃ j,i≤j ∧ j+2≤i+k ∧ s.Trigger n j := by
  induction k with
  | zero => left;rw [Nat.add_zero,a,b];trivial
  | succ k ih =>
    rcases ih with v|⟨j,l,r,t⟩
    · have ne : s.phase n (i+k+1) false≠s.phase n (i+k+1) true :=
        Ne.symm (opposite d (i:=i+k+1) (by omega))
      rw [phase_step (s:=s) (by omega),phase_step (s:=s) (by omega)] at ne
      rcases walk _ _ _ v ne with h|⟨x,y,z⟩
      · left;rw [← Nat.add_assoc,phase_step (s:=s) (by omega),phase_step (s:=s) (by omega)];exact h
      right
      cases k with
      | zero => rw [Nat.add_zero,a] at x;contradiction
      | succ k =>
        rw [← Nat.add_assoc,phase_step (s:=s) (by omega)] at x y
        obtain ⟨q,r,s⟩ := incoming _ _ _ x y
        exact ⟨i+k,by omega,by omega,s,z,q,r⟩
    exact .inr ⟨j,l,by omega,t⟩

theorem find_trigger (d : s.Doubles n) (b : Nat) (hb : s.edge (n+1)+2≤b) :
    ∃ j,b≤j ∧ j<b+4*s.size n ∧ s.Trigger n j := by
  have g := far (s:=s) n
  obtain ⟨k,hk,lt,a⟩ := anchor d b (by omega)
  have o := contrast d (i:=k) (by omega) a.old
  rw [a.new] at o
  have z₁ : s.tape n (k+s.size n)=false := ((ring s n).stable k (by omega)).trans a.old
  have z₂ : s.tape n (k+2*s.size n)=false := by
    rw [show k+2*s.size n=k+s.size n+s.size n by omega,(ring s n).stable _ (by omega)]
    exact z₁
  have e₁ : state (s.tape n) (k+s.size n+1)=hot := by rw [at_zero _ z₁];exact if_pos o
  have e₂ : state (s.tape n) (k+2*s.size n+1)=cold := by
    have v : scan (s.tape n) (k+2*s.size n)=false :=
      (coincides d _ (by omega)).trans a.new
    rw [at_zero _ z₂,v];rfl
  let i := k+s.size n+1
  have x : s.phase n i false=hot := e₁
  have y : s.phase n i true=cold := by
    change state (s.tape n) (i+s.size n)=cold
    rw [show i+s.size n=k+2*s.size n+1 by unfold i;omega,e₂]
  have h := reach d (i:=i) (by unfold i;omega) x y (s.size n)
  rcases h with h|⟨j,l,r,t⟩
  · have c : s.phase n (i+s.size n) false=cold := y
    have f : s.phase n (i+s.size n) true=hot := by
      change s.phase n (i+s.size n+s.size n) false=hot
      rw [show i+s.size n+s.size n=i+2*s.size n by omega,
        phase_period d (by unfold i;omega),x]
    rw [c,f] at h
    exact False.elim h
  exact ⟨j,by unfold i at *;omega,by unfold i at *;omega,t⟩

end Rule30.RingScan
