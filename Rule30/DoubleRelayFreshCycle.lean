import Rule30.DoubleRelayFreshTable

/-! Every cycle, including the very first one, accepts the same four
register values and the same physical pair of read sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh

def index (s : Supply) (k i : Nat) := turns s.later*k+i
def command (s : Supply) (n : Nat) :=
  instruction (old s (n/turns s.later)) (n%turns s.later)
def result (s : Supply) (z : Bits) (n : Nat) :=
  code (old s (n/turns s.later)) (spin z (n/turns s.later)) (n%turns s.later)
def marker (s : Supply) (k i : Nat) := index s k (resume s.later+3+i)
def cross (s : Supply) (k j u : Nat) := index s k (4*j+6+u)
def reuse (s : Supply) (k i : Nat) := index s k (resume s.later+i)

theorem positive (m : Word) : 0<turns m := by unfold turns;omega
theorem count (s : Supply) (k : Nat) : turns (old s k)=turns s.later := by
  simp [turns,old_length]
theorem begin (s : Supply) (k : Nat) : resume (old s k)=resume s.later := by
  simp [resume,old_length]

theorem clock (s : Supply) (k i : Nat) (l : i<turns s.later) :
    index s k i/turns s.later=k ∧ index s k i%turns s.later=i := by
  rw [index,Nat.mul_add_div (positive _),Nat.div_eq_of_lt l,Nat.add_comm (turns s.later*k),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem atTime (s : Supply) (z : Bits) (k i : Nat) (l : i<turns s.later) :
    result s z (index s k i)=code (old s k) (spin z k) i := by
  rw [result,(clock s k i l).1,(clock s k i l).2]

theorem firstCode (s : Supply) (z : Bits) : result s z 0=pack z := by
  simp [result,Nat.zero_mod,spin,code,frontCode]

theorem recurrence (s : Supply) (z : Bits) (n : Nat) :
    command s n (result s z n)=result s z (n+1) := by
  let k := n/turns s.later
  let i := n%turns s.later
  have a : i<turns s.later := Nat.mod_lt _ (positive _)
  have e : n=index s k i := (Nat.div_add_mod n (turns s.later)).symm
  have u : i<turns (old s k) := by rwa [count]
  rw [e,command,(clock s k i a).1,(clock s k i a).2,atTime _ _ _ _ a,progress _ _ _ u]
  by_cases v : i+1<turns s.later
  · rw [show index s k i+1=index s k (i+1) by unfold index;omega,atTime _ _ _ _ v]
  rw [show index s k i+1=index s (k+1) 0 by unfold index;rw [Nat.mul_succ];omega,
    atTime _ _ _ _ (positive _),show i+1=turns (old s k) by rw [count];omega,endAt,spin]
  rfl

theorem fixed (s : Supply) (n : Nat) (u : turns s.later≤n) :
    command s (n+turns s.later)=command s n := by
  have e := Nat.div_pos u (positive _)
  have h := Nat.div_pos (show turns s.later≤n+turns s.later by omega) (positive _)
  simp [command,old,show n/turns s.later≠0 by omega,
    show (n+turns s.later)/turns s.later≠0 by omega]

theorem atFront (s : Supply) (z : Bits) (k i : Nat) (l : i<6) :
    result s z (index s k i)=frontCode (spin z k) i := by
  rw [atTime _ _ _ _ (by unfold turns;omega),code,if_pos l]

theorem atReuse (s : Supply) (z : Bits) (k i : Nat) (l : i<9) :
    result s z (reuse s k i)=Admission.code [] (spin z k) i := by
  rw [reuse,atTime _ _ _ _ (by unfold turns resume;omega),←begin s k,arrival]

theorem atMarker (s : Supply) (z : Bits) (k i : Nat) (l : i<6) :
    result s z (marker s k i)=emit i (spin z k) := by
  rw [marker,Nat.add_assoc]
  exact (atReuse s z k (3+i) (by omega)).trans (emitAt [] _ i l)

theorem atCross (s : Supply) (z : Bits) (k j u : Nat) (l : j<s.later.length) (h : u≤4) :
    result s z (cross s k j u)=crossing (bit (old s k) j) (spin z k) u := by
  rw [cross,atTime _ _ _ _ (by unfold turns;omega)]
  exact crossAt _ _ _ _ (by rwa [old_length]) h

theorem occurrence (s : Supply) (z : Bits) (n : Nat) :
    result s z n=0 ↔ ∃ k i,i<6 ∧ n=marker s k i ∧ spin z k=target i := by
  constructor
  · intro g
    let k := n/turns s.later
    let p := n%turns s.later
    have a : p<turns (old s k) := by rw [count];exact Nat.mod_lt _ (positive _)
    obtain ⟨i,l,v,h⟩ := (isZero (old s k) (spin z k) p a).mp g
    rw [begin] at v
    exact ⟨k,i,l,by unfold marker index;rw [←v];exact (Nat.div_add_mod n _).symm,h⟩
  rintro ⟨k,i,l,rfl,h⟩
  rw [atMarker _ _ _ _ l,pulse];exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
