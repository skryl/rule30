import Rule30.DoubleRelayAlternate

/-!
At the short word's final position the long word has a zero.
Exactly one branch therefore appends the padding and 11. At
the final position of the long word only that word appends 01.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

theorem suppress (w r : Word) (l : w.head?=some false) : pop r w=w.tail := by
  cases w with
  | nil => contradiction
  | cons b w => cases b <;> simp_all [pop]

theorem branch (d : Data) (g : Good d) (b : Bool) :
    pop (pad d++[true,true]) (tape d b (d.v.length+2))=tape d b (d.v.length+2+1) := by
  cases b
  · rw [tape,if_neg (by omega),tape,if_pos ⟨rfl,by omega⟩]
    change pop _ ((d.v++[true]).drop d.v.length)=
      ((lastWord d++pad d).drop (d.v.length+1))++[true,true]
    have e : (lastWord d).length=d.v.length+1 := by simp [lastWord]
    rw [List.drop_left,←e,List.drop_left]
    rfl
  rw [tape,if_neg (by simp),tape,if_neg (by simp),suppress _ _ (by rw [List.head?_drop];exact g),
    List.tail_drop]

theorem advanceWord (d : Data) (g : Good d) (b : Bool) (p : Nat) (l : p<span d+2) :
    pop (appendant d p) (tape d b p)=tape d b (p+1) := by
  match p with
  | 0 => cases b <;> rfl
  | 1 =>
    rw [tape,tape,if_neg (show ¬(b=false ∧ d.v.length<0) by omega)]
    cases b <;> rfl
  | i+2 =>
    rw [appendant,if_neg (by omega)]
    by_cases e : i=d.v.length
    · subst i;rw [if_pos rfl];exact branch d g b
    rw [if_neg e,blank,tape,tape]
    by_cases u : b=false ∧ d.v.length<i
    · rw [if_pos u,if_pos ⟨u.1,by omega⟩,
        List.tail_append_of_ne_nil (by rw [ne_eq,List.drop_eq_nil_iff,length];omega),
        List.tail_drop]
    rw [if_neg u,if_neg (show ¬(b=false ∧ d.v.length<i+1) from fun h => u ⟨h.1,by omega⟩),List.tail_drop]

def step (d : Data) (n : Nat) := command d (atPhase d n)
def swap (b : Bool) (k : Nat) := if k%2=0 then b else !b
def lane (d : Data) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => if atPhase d n=span d+2 then !(lane d b n) else lane d b n

def result (d : Data) (b : Bool) (n : Nat) := mark d (lane d b n) (atPhase d n)
def queue (d : Data) (b : Bool) (n : Nat) := tape d (lane d b n) (atPhase d n)
def here (d : Data) (b : Bool) (n : Nat) : CTS.Config (tag d) :=
  ⟨⟨atPhase d n,inside d n⟩,queue d b n⟩

theorem swap_succ (b : Bool) (k : Nat) : swap b (k+1)=!(swap b k) := by
  unfold swap
  split <;> split <;> simp_all <;> omega

theorem flat (d : Data) (b : Bool) (k i : Nat) (l : i<turns d) :
    lane d b (k*turns d+i)=lane d b (k*turns d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,lane,again,atPhase,Nat.mod_eq_of_lt (by omega),
      if_neg (by unfold turns at l;omega),ih (by omega)]

theorem cycle (d : Data) (b : Bool) (k : Nat) :
    lane d b (k*turns d)=swap b k := by
  induction k with
  | zero => simp [lane,swap]
  | succ k ih =>
    rw [Nat.succ_mul,show k*turns d+turns d=k*turns d+(span d+2)+1 by unfold turns;omega,
      lane,again,atPhase,Nat.mod_eq_of_lt (by unfold turns;omega),if_pos rfl,
      flat _ _ _ _ (by unfold turns;omega),ih,swap_succ]

theorem segment (d : Data) (b : Bool) (k i : Nat) (u : i<turns d) :
    result d b (k*turns d+i)=mark d (swap b k) i ∧
      queue d b (k*turns d+i)=tape d (swap b k) i := by
  have e : atPhase d (k*turns d+i)=i := (again _ _ _).trans (Nat.mod_eq_of_lt u)
  simp only [result,queue,flat d b k i u,cycle,e, and_self]

theorem alive (d : Data) (b : Bool) (n : Nat) :
    result d b n≠0 ∧ (queue d b n).head?=some (symbol (result d b n)) :=
  decoded _ _ _ (inside d n)

theorem live (d : Data) (b : Bool) (n : Nat) : ¬CTS.halted (here d b n) := by
  have e := (alive d b n).2
  intro u
  rw [show queue d b n=[] from u] at e
  contradiction

theorem advance (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    step d n (result d b n)=result d b (n+1) ∧
      pop (appendant d (atPhase d n)) (queue d b n)=queue d b (n+1) := by
  have u := inside d n
  unfold step result queue
  rw [phaseStep,lane]
  by_cases l : atPhase d n<span d+2
  · rw [Nat.mod_eq_of_lt (by unfold turns;omega),if_neg (by omega)]
    exact ⟨advanceMark _ _ _ l,advanceWord d g _ _ l⟩
  rw [show atPhase d n=span d+2 by unfold turns at u;omega,if_pos rfl,
    show (span d+2+1)%turns d=0 from Nat.mod_self _]
  exact wrap _ _

theorem ordinary (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    CTS.next (here d b n)=here d b (n+1) := by
  have v : queue d b n≠[] := live d b n
  simp only [here,phaseStep]
  rw [←(advance d g b n).2,CTS.next]
  cases e : queue d b n with
  | nil => contradiction
  | cons h w => rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
