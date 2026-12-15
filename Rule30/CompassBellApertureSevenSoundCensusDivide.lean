import Rule30.CompassBellApertureSevenSoundCensusRotor

/-! Exhaustion at a power of two has a closed command count.
Every other positive population eventually copies indefinitely. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)

def Stops (s : State) (t : Nat) :=
  CTS.halted (step s t) ∧ ∀i<t,¬CTS.halted (step s i)

theorem shrink (s : State) : s.tape.length≤(CTS.next s).tape.length+1 := by
  cases s with
  | mk phase w =>
    cases w with
    | nil => simp
    | cons b v => cases b <;> simp [CTS.next]

theorem before (s : State) {t : Nat} (l : t<s.tape.length) :
    ¬CTS.halted (step s t) := by
  induction t generalizing s with
  | zero =>
    change s.tape≠[]
    intro u
    rw [u,List.length_nil] at l
    omega
  | succ t ih =>
    have := shrink s
    exact ih (CTS.next s) (by omega)

theorem combine {s : State} {t m : Nat} (u : m≤s.tape.length) (h : Stops (step s m) t) :
    Stops s (m+t) := by
  refine ⟨by rw [add];exact h.1,?_⟩
  intro i l
  by_cases g : i<m
  · exact before s (by omega)
  rw [show i=m+(i-m) by omega,add]
  exact h.2 _ (by omega)

def commands (d : Nat) := 8*2^d-3

theorem drained (d : Nat) : Stops (active (2^d)) (commands d) := by
  induction d with
  | zero =>
    change Stops (active (2*0+1)) (4*(2*0+1)+1)
    apply combine (Nat.le_of_eq (size _ (by decide)).symm)
    rw [odd]
    exact ⟨rfl,fun _ g => before (middle 0) g⟩
  | succ d ih =>
    have h : commands (d+1)=4*(2*(2^d))+commands d := by
      have p := Nat.two_pow_pos d
      unfold commands;rw [Nat.pow_succ];omega
    rw [h,Nat.pow_succ,Nat.mul_comm _ 2]
    have p := Nat.two_pow_pos d
    apply combine (Nat.le_of_eq (size _ (by omega)).symm)
    rw [even _ p];exact ih

def Late (s : State) := ∃t p n, p%4=1 ∧ step s t=cfg p (group (n+1))
def Alive (s : State) := ∀t,¬CTS.halted (step s t)

theorem continues {s : State} {m : Nat} (u : m≤s.tape.length)
    (g : Alive (step s m) ∧ Late (step s m)) : Alive s ∧ Late s := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases h : i<m
    · exact before s (by omega)
    rw [show i=m+(i-m) by omega,add];exact g.1 _
  obtain ⟨t,p,n,l,r⟩ := g.2
  exact ⟨m+t,p,n,l,by rw [add,r]⟩

theorem repeatBlock (p n : Nat) (h : p%4=1) :
    step (cfg p (group (n+1))) 4=cfg (p+4) (group (n+1)) := by
  rw [group,copy _ h,←show group 1=A from rfl,←join];rfl

theorem immortal (p n : Nat) (h : p%4=1) :
    Alive (cfg p (group (n+1))) := by
  intro t
  induction t using Nat.strongRecOn generalizing p with
  | ind t ih =>
    by_cases l : t<4
    · exact before _ (by change t<(group _).length;rw [width];omega)
    rw [show t=4+(t-4) by omega,add,repeatBlock _ _ h]
    exact ih _ (by omega) _ (by omega)

theorem trapped (n : Nat) : Alive (middle (n+1)) ∧ Late (middle (n+1)) := by
  have w : (middle (n+1)).tape.length=4*(n+1)+1 := by
    change (group (n+1)++B).length=_
    rw [List.length_append,width];rfl
  apply continues (Nat.le_of_eq w.symm)
  rw [rescue]
  have h : (if n%2=0 then 1 else 5)%4=1 := by split <;> decide
  exact ⟨immortal _ _ h,0,_,_,h,rfl⟩

abbrev Power := Population.Power

theorem safe (k : Nat) (u : 0<k) (h : ¬Power k) :
    Alive (active k) ∧ Late (active k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    apply continues (s:=active k) (Nat.le_of_eq (size k u).symm)
    obtain g|g : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
    · rw [g,even _ (by omega)]
      refine ih _ (by omega) (by omega) ?_
      rintro ⟨d,l⟩
      exact h ⟨d+1,by rw [Nat.pow_succ,←l];omega⟩
    have w : k≠1 := fun e => h ⟨0,e⟩
    rw [g,odd,show k/2=k/2-1+1 by omega]
    exact trapped _

end Rule30.Watched.Control.Seven.Edge.Sound.Census
