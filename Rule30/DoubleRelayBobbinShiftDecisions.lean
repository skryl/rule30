import Rule30.DoubleRelayBobbinShiftFeedback

/-! With feedback, the old decision changes the left number by one,
thereby changing the next parity. Nonetheless every finite decision
string occurs. Each positive input produces a sequence which is not
eventually periodic, and the right register retains it in full. -/
namespace Rule30.DoubleRelay.Bobbin.Shift.Feedback
set_option Elab.async false

def bit (s : State) (k : Nat) := low (runState s k).x

theorem next (s : State) (k : Nat) :
    runState s (k+1)=act (runState s k) := rfl

theorem delayed (s : State) (k : Nat) : (runState s (k+1)).pc=bit s k := rfl

theorem previous (s : State) (k : Nat) :
    (runState s (k+1)).y/2=(runState s k).y ∧
    (runState s (k+1)).y.testBit 0=bit s k := by
  rw [next,operation,←test,bit]
  simp only [low,decide_eq_decide]
  omega

theorem saved (s : State) (k j : Nat) : (runState s (k+1+j)).y.testBit j=bit s k := by
  induction j with
  | zero => exact (previous s k).2
  | succ j ih => rw [Nat.add_succ,Nat.testBit_succ,(previous s _).1,ih]

theorem original (s : State) (k : Nat) : (runState s k).y/2^k=s.y := by
  induction k with
  | zero => simp [runState,state]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,←Nat.div_div_eq_div_mul,(previous s _).1,ih]

theorem more (s : State) (h : 0<s.x) (k : Nat) : s.x+k≤(runState s k).x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [next,operation]
    dsimp only
    omega

theorem strict (s : State) (h : 0<s.x) (u p : Nat) (l : 0<p) :
    (runState s u).x<(runState s (u+p)).x := by
  have a := more s h u
  have z := more (runState s u) (by omega) p
  rw [show runState s (u+p)=runState (runState s u) p from shiftState control s u p]
  omega

/-- Equal delayed bits and an even input difference preserve the
delayed bit for another round. -/
theorem double {s v : State} (h : v.pc=s.pc) (d : Nat) (a : v.x=s.x+2*d) :
    (act v).pc=(act s).pc ∧ (act v).x=(act s).x+3*d := by
  rw [operation,operation]
  simp only [low,h,a,decide_eq_decide]
  omega

theorem through {s v : State} (h : v.pc=s.pc) (k d : Nat) (a : v.x=s.x+2^k*d) :
    (runState v k).pc=(runState s k).pc ∧
    (runState v k).x=(runState s k).x+3^k*d := by
  induction k generalizing d with
  | zero => exact ⟨h,by simpa [runState,state] using a⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at a
    obtain ⟨p,b⟩ := ih _ a
    rw [Nat.mul_left_comm] at b
    rw [next,next,Nat.pow_succ,Nat.mul_comm (3^k) 3,Nat.mul_assoc]
    exact double p _ b

theorem opposite {s v : State} (h : v.pc=s.pc) (k d : Nat)
    (a : v.x=s.x+2^k*d) (o : d%2=1) : bit v k≠bit s k := by
  have z : 3^k*d%2=1 := by
    clear h a
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.pow_succ,Nat.mul_comm (3^k) 3,Nat.mul_assoc];omega
  rw [bit,bit,(through h k d a).2]
  simp only [low,ne_eq,decide_eq_decide]
  omega

theorem sameBits {s v : State} (h : v.pc=s.pc) (k j : Nat)
    (a : v.x=s.x+2^k) (l : j<k) : bit v j=bit s j := by
  have e : 2^k=2^j*(2^(k-j-1)*2) := by
    rw [←Nat.pow_succ,←Nat.pow_add,show j+(k-j-1+1)=k by omega]
  rw [e] at a
  rw [bit,bit,(through h j _ a).2,←Nat.mul_assoc]
  simp only [low,decide_eq_decide]
  omega

theorem choose (y : Nat) (f : Nat → Bool) (m : Nat) :
    ∃x,0<x ∧ x≤2^m ∧ ∀j<m,bit (source x y) j=f j := by
  induction m with
  | zero => exact ⟨1,by decide,by decide,by intro j l;omega⟩
  | succ m ih =>
    obtain ⟨x,h,l,a⟩ := ih
    rw [Nat.pow_succ]
    by_cases b : bit (source x y) m=f m
    · exact ⟨x,h,by omega,fun j v => by
        by_cases w : j=m
        · rw [w,b]
        exact a j (by omega)⟩
    have z := opposite (s:=source x y) (v:=source (x+2^m) y) rfl m 1
      (by simp [source]) (by decide)
    refine ⟨x+2^m,by omega,by omega,fun j v => ?_⟩
    by_cases w : j=m
    · subst j
      rw [Bool.eq_not_of_ne z,Bool.eq_not_of_ne b,Bool.not_not]
    rw [sameBits (s:=source x y) (v:=source (x+2^m) y) rfl m j rfl (by omega)]
    exact a j (by omega)

private theorem factor (n : Nat) (h : 0<n) : ∃k d,n=2^k*d ∧ d%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n%2=1
    · exact ⟨0,n,by simp,l⟩
    obtain ⟨k,d,e,o⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨k+1,d,?_,o⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,←e]
    omega

theorem slide (s : State) (u k : Nat) : bit s (u+k)=bit (runState s u) k := by
  rw [bit,bit,runState,shiftState];rfl

theorem changing (s : State) (h : 0<s.x) (u p : Nat) (l : 0<p) :
    ∃k≥u,bit s (k+p)≠bit s k := by
  by_cases e : bit s (u+p)=bit s u
  · have b := strict s h (u+1) p l
    obtain ⟨k,d,a,o⟩ := factor ((runState s (u+1+p)).x-(runState s (u+1)).x) (by omega)
    have m : (runState s (u+1+p)).pc=(runState s (u+1)).pc := by
      rw [show u+1+p=u+p+1 by omega,delayed,delayed,e]
    refine ⟨u+1+k,by omega,?_⟩
    rw [show u+1+k+p=u+1+p+k by omega,slide,slide s (u+1)]
    exact opposite m k d (by omega) o
  exact ⟨u,by omega,e⟩

end Rule30.DoubleRelay.Bobbin.Shift.Feedback
