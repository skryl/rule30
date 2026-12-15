import Rule30.CompassBellCrestGridPaceClock

/-!
In every live command the 10th and 11th offsets always sample
the same two phases. At phase 15 the physical bit controlling
the next Rule 30 alarm is the exact cyclic tag head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
open Bell.Crest.Scan.Split.Grid.Pace (Job)

variable {a : Job} {j : Nat}

theorem west (a : Job) : Lower (layout a) 0 0 := by
  intro i
  apply Eq.trans _ (intact 0 i)
  change Compare.board .gt _ _ _=_
  rw [literal,if_neg]
  · rfl
  unfold firstPort secondPort origin
  change ¬((0:Int)-↑i=533*↑(first a)+55 ∨ (0:Int)-↑i=533*↑(second a)+61)
  omega

theorem persists {t : Nat} (a : Job) (p : Clear (layout a) t) :
    Lower (run (layout a) t) 0 t := by
  induction t with
  | zero => exact west a
  | succ t ih =>
    apply (ih (fun i h => p _ (by omega))).next
    exact fun e => p _ (Nat.lt_succ_self _) ((Canal.atZero _).mpr e)

theorem pair (p : ready a j) : gate a j 0=false ∧ gate a j 1=false ∧ sample a j 0=false := by
  have v := prior p
  have w : gate a j 0=false := by
    rw [gate,scene,←run_add,(persists a (t:=13*j+10) (fun _ e => v _ (by omega))).current,
      clock,show (13*j+10)%13=10 by omega]
    decide +kernel
  refine ⟨w,?_,?_⟩
  · cases l : gate a j 1 with
    | false => rfl
    | true =>
      rw [gate,scene,←run_add] at w l
      exact (v _ (show 13*j+10<13*j+11 by omega) ((Canal.atZero _).mpr ⟨w,l⟩)).elim
  rw [sample,scene,←run_add,(persists a v).current,clock,show (13*j+11)%13=11 by omega]
  decide +kernel

theorem transfer (p : ready a j) : sample a j 1=gate a j 2 := by
  obtain ⟨z,u,_⟩ := pair p
  change Rule30.step (gate a j) 1=_
  rw [Rule30.step,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,z,u]
  simp [localRule]

theorem carries (p : ready a j) (q : (a.atStep j).phase=model.mark) :
    (a.atStep j).tape.head?=some (gate a j 2) := by
  have e := immediate p
  rw [Canal.atZero,hit,(pair p).2.2,Int.zero_add,transfer p,Plan.Target.marked] at e
  have l := a.active p
  cases t : (a.atStep j).tape with
  | nil => contradiction
  | cons v vs =>
    rw [t] at e
    cases v <;> cases r : gate a j 2 <;> simp [r,q] at e ⊢

theorem intervene (p : ready a j) (v : Bool) :
    Watched.alarm.fires (Rule30.step (trial (gate a j) 2 v)) ↔ v=true := by
  obtain ⟨z,u,w⟩ := pair p
  change Rule30.step (gate a j) 0=false at w
  rw [Rule30.step] at w
  rw [Canal.atZero,hit,Rule30.step,Rule30.step]
  simp only [trial,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide]
  simp [z,u,localRule] at w ⊢
  exact fun _ => w

theorem candidate (a : Job) : gate a a.testAt 2=decide a.hit := by
  have u := carries (a:=a) (j:=a.testAt) a.live a.candidate.1
  exact Option.some.inj (u.symm.trans a.candidate.2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
