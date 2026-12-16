import Rule30.PentaSpliceChimeEdit

/-! Arbitrarily many actual negative tests before a positive one.
The same fixed three-operation run can instead miss forever, or
become persistently positive after one intervention. -/
namespace Rule30.Penta.Splice.Chime
namespace Trials
set_option Elab.async false
variable {n k i t : Nat}

def test (a : Bool × Bool) := a.1 && a.2
def control (j : Nat) := (decide (j%3=2),false)
def silent : Tape := ⟨control⟩
def forever : Source :=
  ⟨silent,3,by
    refine ⟨by decide,?_⟩
    intro j _
    simp [silent,control,Nat.add_mod],test⟩

theorem register (i : Nat) : silent.stateAt false i=decide (i%3=1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Tape.stateAt,ih]
    simp only [silent,control,op,result,Bool.false_or,decide_eq_true_eq]
    by_cases e : i%3=2
    · simp [e,show (i+1)%3≠1 by omega]
    rw [if_neg e]
    by_cases q : i%3=1
    · simp [q,show (i+1)%3≠1 by omega]
    simp [q,show (i+1)%3=1 by omega]

theorem no (i : Nat) : forever.ring false i=false := by
  change test (pair silent false i)=false
  rw [pair,register]
  simp only [test,silent,control,Bool.false_or]
  by_cases e : i%3=2
  · simp [e]
  simp [e]

theorem miss (k : Nat) : pair silent false (3*k+2)=(true,false) := by
  rw [pair,register]
  simp [silent,control,show (3*k+2)%3=2 by omega]

theorem quiet (t : Nat) : alarm test (run (silent.begin false)) t=false := by
  cases q : alarm test (run (silent.begin false)) t with
  | false => rfl
  | true =>
    obtain ⟨i,_,v⟩ := ((normal silent false).sounds test _).mp q
    exact False.elim (Bool.false_ne_true ((no i).symm.trans v))

theorem nonempty : ¬Halts CTS.next CTS.halted (forever.start false) := by
  rw [forever.empties]
  rintro ⟨t,g⟩
  exact Bool.false_ne_true ((quiet t).symm.trans g)

/-- On this silent run one generated high is substituted for the
low NOR wire of trial n. The next NOR is unchanged. -/
def film (n : Nat) := Edit.film silent false (3*n) true
def seen (n : Nat) := Edit.seen silent false (3*n) true
def reg (n : Nat) := Edit.reg silent false (3*n) true

theorem sync (n : Nat) : Sync (film n) (seen n) := Edit.synchronized silent false (3*n) true

theorem changed (n : Nat) :
    let t := 65*(3*n)+13
    let j : Int := -4-27*(↑(3*n:Nat):Int)
    run (silent.begin false) t j=false ∧ film n t j=true ∧
    (∀v,v≠j → film n t v=run (silent.begin false) t v) ∧
    (∀u,u<t → film n u=run (silent.begin false) u) := by
  have g := congrArg Prod.snd ((normal silent false) (3*n)).2
  simp only [pair,register] at g
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa [silent,control,show 3*n%3≠1 by omega] using g
  · rw [film,Edit.film,if_neg (by omega),Nat.sub_self,run,Tape.test,if_pos rfl]
  · intro v q
    rw [film,Edit.film,if_neg (by omega),Nat.sub_self,run,Tape.test,if_neg q]
  intro u q
  rw [film,Edit.film,if_pos q]

theorem inverted (h : 3*n<i) : reg n i=(!silent.stateAt false i) := by
  unfold reg
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Edit.reg,Tape.stateAt]
    by_cases g : i=3*n
    · rw [if_pos g,register]
      simp [silent,control,result,op,show i%3=0 by omega]
    rw [if_neg g,ih (by omega)]
    simp only [op,silent,control,result,Bool.false_or]
    split <;> simp

theorem affected (n i : Nat) :
    seen n i=(decide (i%3=2),
      if i<3*n then decide (i%3=1) else decide (i%3≠1)) := by
  rw [seen,Edit.seen]
  by_cases h : i<3*n
  · rw [if_pos h,if_neg (by omega : i≠3*n),Edit.same (by omega),register]
    simp [silent,control]
  rw [if_neg h]
  by_cases e : i=3*n
  · rw [if_pos e]
    simp [silent,control,show i%3=0 by omega]
  rw [if_neg e,show Edit.reg silent false (3*n) true i=(!silent.stateAt false i) from
    inverted (by omega),register]
  simp [silent,control]

theorem signal (n i : Nat) : test (seen n i)=true ↔ 3*n≤i ∧ i%3=2 := by
  rw [affected,test]
  by_cases g : i<3*n
  · rw [if_pos g];simp;omega
  rw [if_neg g];simp;omega

theorem reports (n t : Nat) :
    alarm test (film n) t=true ↔ ∃k,n≤k ∧ t=65*(3*k+2)+13 := by
  rw [(sync n).sounds]
  constructor
  · rintro ⟨i,g,q⟩
    obtain ⟨a,b⟩ := (signal n i).mp q
    exact ⟨i/3,by omega,by omega⟩
  rintro ⟨k,g,rfl⟩
  exact ⟨_,rfl,(signal n _).mpr (by omega)⟩

theorem first (n : Nat) : First test (film n) (65*(3*n+2)+13) := by
  refine ⟨?_,(reports n _).mpr ⟨n,by omega,rfl⟩⟩
  intro t l
  cases g : alarm test (film n) t
  · rfl
  obtain ⟨k,a,b⟩ := (reports n _).mp g
  omega

end Trials
end Rule30.Penta.Splice.Chime
