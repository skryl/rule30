import Rule30.HiddenTileDrumLow

/-! A second high phase distinguishes a gate opening by observing
only the first unexpected high next to a low cold cell. -/
namespace Rule30.HiddenTile.Drum

variable {x : Row} {a : Path} {j n t : Nat}

theorem highThree (h : Before x (field (7*n+3)) j) (pos : (j+1+n)%13=0)
    (b : x j=true) : State x (j+1:Nat) 3 := by
  refine ⟨x (↑j+1),?_⟩
  intro i hi
  rw [show (↑(j+1):Int)=↑j+1 by omega]
  by_cases z : i=↑j+1
  · rw [z,Int.sub_self]
    cases x (↑j+1) <;> decide
  by_cases v : i=j
  · subst i
    rw [b,show (↑j:Int)-(↑j+1)= -1 by omega]
    cases x (↑j+1) <;> decide
  rw [h _ (by omega),field,show (7*n+3)%7=3 by omega,show (7*n+3)/7=n by omega,
    repeatLane 3 (j:=i-(↑j+1)) (by omega)]
  by_cases q : i-(↑j+1)< -3
  · rw [front,if_pos q]
  rcases show i-(↑j+1)= -3 ∨ i-(↑j+1)= -2 by omega with y|y <;> rw [y] <;>
    cases x (↑j+1) <;> decide

theorem positive (h : Until x a t) (p : ∀ i<t, 0<a i)
    (v : t%7=3) (pos : (a t+1+t/7)%13=0) (b : run x t (a t)=true) :
    First x (t+7*a t+4) := by
  have q : Before (run x t) (field (7*(t/7)+3)) (a t) := by
    rw [show 7*(t/7)+3=t by omega]
    exact h.cut
  rw [show t+7*a t+4=t+(7*(a t+1)-3) by omega]
  exact ((highThree q pos b).delayed (by decide) (by omega)).after (h.earlier p)

def fixed (j : Nat) : Path := fun _ => j
def Ready (x : Row) (j : Nat) :=
  Before x (field 0) j ∧ ∀ t, Until x (fixed j) t →
    field t (↑j-1)=false → run x t j≠field t j → t%7=3 ∧ (j+1+t/7)%13=0

theorem trial (q : Ready x j) (prior : Until x (fixed j) t)
    (h : ¬pass x (fixed j) t) :
    t%7=3 ∧ (j+1+t/7)%13=0 ∧ run x t j=true := by
  have c : field t (↑j-1)=false ∧ run x t j≠field t j := by
    apply Classical.byContradiction
    intro no
    exact h ⟨by unfold fixed;omega,fun _ u => Classical.byContradiction fun v => no ⟨u,v⟩,
      fun w => (Int.lt_irrefl _ w).elim⟩
  obtain ⟨v,m⟩ := q.2 t prior c.1 c.2
  have g := c.2
  rw [field,v,repeatLane 3 (j:= -1) (by omega)] at g
  exact ⟨v,m,by cases p : run x t j with
    | false => rw [p] at g;exact False.elim (g (by decide))
    | true => rfl⟩

theorem fail {k : Nat} (q : Ready x j) (w : ¬pass x (fixed j) k) :
    ∃ r, Until x (fixed j) r ∧ r%7=3 ∧ (j+1+r/7)%13=0 ∧ run x r j=true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ok : ∀ r<k, pass x (fixed j) r
    · exact ⟨k,⟨q.1,ok⟩,trial q ⟨q.1,ok⟩ w⟩
    apply Classical.byContradiction
    intro no
    exact ok fun r l => Classical.byContradiction fun u => no (ih r l u)

theorem listens (q : Ready x j) (p : 0<j) :
    alarm.eventually x ↔ ∃ t, t%7=3 ∧ (j+1+t/7)%13=0 ∧ run x t j=true := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    apply never (a:=fixed j) q.1 (fun _ => p) _ hit
    intro t
    apply Classical.byContradiction
    intro w
    obtain ⟨r,_,y⟩ := fail q w
    exact no ⟨r,y⟩
  rintro ⟨t,v,m,b⟩
  by_cases a : ∀ r<t, pass x (fixed j) r
  · exact ⟨_,(positive (a:=fixed j) ⟨q.1,a⟩ (fun _ _ => p) v m b).1⟩
  apply Classical.byContradiction
  intro no
  apply a
  intro r _
  apply Classical.byContradiction
  intro w
  obtain ⟨i,u,z,g,l⟩ := fail q w
  exact no ⟨_,(positive u (fun _ _ => p) z g l).1⟩

end Rule30.HiddenTile.Drum
