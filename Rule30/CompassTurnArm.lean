import Rule30.CompassTurnRoute

/-!
The long branch is taken exactly on a zero-to-one transition of
the opposite word at the later visit. On the short branch this
visit lies outside the command. All times refer to the same run.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn.Panel
open Gray (Words state index)
open Tally (Board)
open Ruler (frame)

variable (q : Panel)

def opening (n : Nat) := q.P*clock n
def finish (n j : Nat) := q.opening n+q.delayAt j

theorem transfer {n j : Nat} (h : j=index n) :
    let k := n+2^j
    q.signal n j 0=true ↔
      q.raw k (j+1)=q.bias (j+1) ∧ q.write k (j+1)=(!q.bias (j+1)) := by
  have a := (q.launch h).2.2.2.2
  obtain ⟨_,_,b,c⟩ := q.forward h
  have e : q.signal n j 0=branch n j := q.gate h 0
  dsimp only
  rw [e,inputs h,b,←c,←a]
  exact (show ∀ r v t : Bool, (v && !(r ^^ (t && v)))=true ↔
        r=t ∧ (r ^^ v)=(!t) by decide) _ _ _

theorem delayed {n j : Nat} (h : j=index n) :
    q.opening n<q.finish n j ∧ q.finish n j<q.opening (n+1) := by
  have p := Gray.Panel.timely q (Nat.le_of_eq (scaled h).1)
  have d := difference n 1
  have f : clock n+Tally.stride (stretch n)≤clock (n+1) := by
    unfold Tally.stride stretch
    omega
  have u := Nat.mul_le_mul_left q.P f
  rw [Nat.mul_add] at u
  unfold opening finish Board.span at *
  unfold opening
  omega

theorem earlier {n m : Nat} (h : n≤m) : q.opening n+(m-n)≤q.opening m := by
  have v := Nat.mul_le_mul_left q.P (monotone h)
  rw [Nat.mul_add] at v
  have f := Nat.le_mul_of_pos_left (m-n) (q.e.positive q.i)
  change m-n≤q.P*(m-n) at f
  unfold opening
  omega

theorem short {n j : Nat} (h : j=index n) (b : branch n j=false) :
    step n=n+1 ∧ q.finish n j<q.opening (step n) ∧
      q.opening (step n)≤q.opening (n+2^j) ∧
      (q.write n j ^^ q.bias j)=(state (step n)).record j := by
  have e : step n=n+1 := by rw [step,←h,b];exact (trials ..).1
  have u := Nat.two_pow_pos j
  rw [e,Gray.change,decide_eq_true h,Bool.xor_true]
  exact ⟨rfl,(q.delayed h).2,by have := q.earlier (show n+1≤n+2^j by omega);omega,
    (q.launch h).2.2.2.2⟩

theorem long {n j : Nat} (h : j=index n) (b : branch n j=true) :
    let m := n+2^j
    step n=n+1+2^(j+1) ∧ q.finish n j<q.opening (n+1) ∧
      q.opening (n+1)≤q.opening m ∧ q.opening m<q.finish m (j+1) ∧
      q.finish m (j+1)<q.opening (step n) ∧
      (state (step n)).record j=(state n).record j ∧
      (q.write m (j+1) ^^ q.bias (j+1))=(state (step n)).record (j+1) := by
  have e : step n=n+1+2^(j+1) := by rw [step,←h,b];exact (trials ..).2
  have v := Nat.two_pow_pos j
  have f := q.delayed (promoted h b).1
  have z := q.earlier (show n+2^j+1≤step n by rw [e,Nat.pow_succ];omega)
  have a := (q.launch (promoted h b).1).2.2.2.2
  dsimp only
  refine ⟨e,(q.delayed h).2,by have := q.earlier (show n+1≤n+2^j by omega);omega,
    f.1,by omega,?_,?_⟩
  · rw [change,target,←h,b];simp
  rw [change,target,←h,b,a,Gray.restoredInterval h]
  simp [show j+1+1≠j by omega]

end Rule30.Rotor.Front.Pair.Compass.Turn.Panel
