import Rule30.WatchHeadCanalSplitClock

/-! A physical head at the same site one tick before each monitored
command. An intervention can set the next verdict either way,
including on a silent infinite trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split

variable {a : Input} {j : Nat}

theorem west (a : Input) : Lower (layout a) 0 0 := by
  intro i
  apply Eq.trans _ (intact 0 i)
  change Compare.board .gt _ _ _=_
  rw [literal,if_neg]
  · rfl
  unfold firstPort secondPort origin
  change ¬((0:Int)-↑i=533*↑(first a)+55 ∨ (0:Int)-↑i=533*↑(second a)+61)
  omega

theorem persists {t : Nat} (a : Input) (p : Clear (layout a) t) :
    Lower (run (layout a) t) 0 t := by
  induction t with
  | zero => exact west a
  | succ t ih =>
    apply (ih (fun i h => p _ (by omega))).next
    exact fun e => p _ (Nat.lt_succ_self _) ((Canal.atZero _).mpr e)

theorem phase (a : Input) (h : 0<j) : sample a j%13=11 := by
  unfold sample report
  rw [if_neg (by omega)]
  split <;> omega

def gate (a : Input) (j : Nat) := run (layout a) (sample a j-1)

theorem next (a : Input) (h : 0<j) :
    Rule30.step (gate a j)=scene a j := by
  have u := phase a h
  rw [scene,gate,←run,show (sample a j-1).succ=sample a j by omega]


theorem pair (p : a.Ready j) (h : 0<j) :
    gate a j 0=false ∧ gate a j 1=false ∧ scene a j 0=false := by
  have q := phase a h
  have v := prior p
  have w : gate a j 0=false := by
    rw [gate,(persists a (t:=sample a j-1) (fun i e => v i (by omega))).current,
      clock,show (sample a j-1)%13=10 by omega]
    decide +kernel
  refine ⟨w,?_,?_⟩
  · cases l : gate a j 1 with
    | false => rfl
    | true => exact (v _ (show sample a j-1<sample a j by omega)
        ((Canal.atZero _).mpr ⟨w,l⟩)).elim
  rw [scene,(persists a v).current,clock,q]
  decide +kernel

theorem transfer (p : a.Ready j) (h : 0<j) : scene a j 1=gate a j 2 := by
  obtain ⟨z,u,_⟩ := pair p h
  rw [←next a h,Rule30.step,show (1:Int)-1=0 by decide,
    show (1:Int)+1=2 by decide,z,u]
  simp [localRule]

theorem actual (p : a.Ready j) (q : (a.atStep j).phase=model.mark) : 0<j := by
  have z := a.phaseAt p
  rw [q] at z
  change 15=j%36 at z
  omega


theorem carries (p : a.Ready j) (q : (a.atStep j).phase=model.mark) :
    (a.atStep j).tape.head?=some (gate a j 2) := by
  have g := actual p q
  have e := immediate p
  rw [Canal.atZero,hit,(pair p g).2.2,Int.zero_add,transfer p g,Plan.Target.marked] at e
  have l := a.active p
  change (a.atStep j).tape≠[] at l
  cases t : (a.atStep j).tape with
  | nil => contradiction
  | cons v vs =>
    rw [t] at e
    cases v <;> cases r : gate a j 2 <;> simp [r,q] at e ⊢


theorem intervene (p : a.Ready j) (h : 0<j) (v : Bool) :
    Watched.alarm.fires (Rule30.step (trial (gate a j) 2 v)) ↔ v=true := by
  obtain ⟨z,u,w⟩ := pair p h
  rw [←next a h,Rule30.step] at w
  rw [Canal.atZero,hit,Rule30.step,Rule30.step]
  simp only [trial,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide]
  simp [z,u,localRule] at w ⊢
  exact fun _ => w

theorem candidate (a : Input) :
    gate a a.checkAt 2=decide a.hit := by
  have u := carries (a:=a) (j:=a.checkAt) a.live a.candidate.1
  exact Option.some.inj (u.symm.trans a.candidate.2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
