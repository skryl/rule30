import Rule30.PentaSpliceChimeTrials

/-! Repeat the same three control phases indefinitely. Raising
one data bit once per period gives precisely the head and read
sequence of the single intervention. The second and later offered
highs are absorbed by the new register state. -/
namespace Rule30.Penta.Splice.Chime.Trials
set_option Elab.async false
variable {n i k t : Nat}

def pulse (n i : Nat) := decide (i%3=0 ∧ i%(3*n+3)=3*n)
def tape (n : Nat) : Tape := ⟨fun i => ((control i).1,pulse n i)⟩

theorem repeats (n : Nat) : (tape n).repeats 0 (3*n+3) := by
  refine ⟨by omega,?_⟩
  intro i _
  simp only [tape,pulse,control,Nat.add_mod_right,show (i+(3*n+3))%3=i%3 by omega]

def late (n : Nat) : Source := ⟨tape n,3*n+3,repeats n,test⟩
def ongoing (n : Nat) : Source := ⟨tape n,3*n+3,repeats n,fun _ => false⟩

theorem wire (n i : Nat) :
    (pulse n i || reg n i)=(if i=3*n then true else reg n i) := by
  by_cases e : i=3*n
  · rw [if_pos e,e]
    simp [pulse,Nat.mod_eq_of_lt (by omega : 3*n<3*n+3),show 3*n%3=0 by omega]
  rw [if_neg e]
  cases q : pulse n i
  · rfl
  rw [pulse,decide_eq_true_eq] at q
  have a : 3*n<i := by
    by_cases g : i≤3*n
    · rw [Nat.mod_eq_of_lt (by omega : i<3*n+3)] at q
      omega
    omega
  rw [inverted a,register]
  simp [q.1]

theorem equalReg (n i : Nat) : (tape n).stateAt false i=reg n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Tape.stateAt,ih,op]
    change result (control i).1 (pulse n i || reg n i)=_
    rw [wire,reg,Edit.reg]
    simp [silent,control,reg]

theorem equalPair (n i : Nat) : pair (tape n) false i=seen n i := by
  rw [pair,equalReg]
  change ((control i).1,pulse n i || reg n i)=_
  rw [wire]
  simp [seen,Edit.seen,silent,control,reg]

theorem equalRead (n t : Nat) :
    read (run ((tape n).begin false)) t=read (film n) t := by
  rw [(normal _ _).every,(sync n).every,equalPair]

theorem repeatSignal (n t : Nat) :
    alarm test (run ((tape n).begin false)) t=true ↔ ∃k,n≤k ∧ t=65*(3*k+2)+13 := by
  rw [←reports,alarm,alarm,equalRead]

theorem generated (h : k<n) :
    read ((late n).movie false) (65*(3*k+2)+13)=some (true,false) := by
  change read (run ((tape n).begin false)) _=_
  rw [equalRead,(sync n).output _ (by decide),if_pos rfl,affected,if_pos (by omega)]
  simp [show (3*k+2)%3=2 by omega]

theorem hits (n : Nat) : First test ((late n).movie false) (65*(3*n+2)+13) := by
  change First test (run ((tape n).begin false)) _
  have g : alarm test (run ((tape n).begin false))=alarm test (film n) := by
    funext t;rw [alarm,alarm,equalRead]
  rw [First,Quiet,g]
  exact first n

theorem actual (n : Nat) :
    (∀i,i<2*(3*n+2+1) → ¬CTS.halted ((late n).atStep false i)) ∧
    CTS.halted ((late n).atStep false (2*(3*n+2+1))) :=
  ((late n).beginEmpty false (3*n+2)).mp (hits n)

theorem active (n i : Nat) :
    let u := ongoing n
    (u.atStep false (2*i)).tape.head?=some (u.movie false (65*i) (7-27*↑i)) ∧
    (u.atStep false (2*i+1)).tape.head?=some (u.movie false (65*i+1) (6-27*↑i)) :=
  Source.literal (u:=ongoing n) (d:=false) (k:=i) (fun _ _ => rfl)

theorem authentic (n k : Nat) :
    let i := 3*k+2
    let u := ongoing n
    (u.atStep false (2*i)).tape.head?=some (decide (n≤k)) ∧
    (alarm test (u.movie false) (65*i+13)=true ↔ n≤k) := by
  dsimp only
  have v : (ongoing n).Clear false (3*k+2) := fun _ _ => rfl
  rw [Source.reached _ _ _ v,((ongoing n).head false (3*k+2)).1]
  change some ((tape n).stateAt false (3*k+2))=_ ∧
    (alarm test (run ((tape n).begin false)) _=true ↔ _)
  rw [repeatSignal,equalReg]
  constructor
  · by_cases e : n≤k
    · rw [inverted (by omega),register]
      simp [e,show (3*k+2)%3=2 by omega]
    rw [reg,Edit.same (by omega),register]
    simp [e,show (3*k+2)%3=2 by omega]
  constructor
  · rintro ⟨j,a,b⟩;omega
  exact fun g => ⟨k,g,rfl⟩

end Rule30.Penta.Splice.Chime.Trials
