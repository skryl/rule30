import Rule30.CompassBellCrestGridSeriesSignal

/-!
One command occupies exactly 13 ordinary ticks, including the
initial command and the entire infinite silent computation.
Within each command read the gate at tick 10 and alarm at 11.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port)
open Bell.Crest.Scan.Split.Grid (Before)
abbrev model := Bell.Crest.Scan.Split.Grid.target

def scene (a : Bank) (j : Nat) := run (layout a) (13*j)
def gate (a : Bank) (j : Nat) := run (scene a j) 10
def sample (a : Bank) (j : Nat) := run (scene a j) 11
def ready (a : Bank) (j : Nat) := Before a.seed j

variable {a b : Bank} {i j : Nat}

theorem prior (e : ready a j) : Clear (layout a) (13*j+11) := by
  intro t l
  by_cases p : a.hit
  · have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    exact (yes p).2 _ (by omega)
  exact fun f => p ((verdict a).mp ⟨_,f⟩)

theorem immediate (e : ready a j) :
    Watched.alarm.fires (sample a j) ↔ model.marked (a.atStep j) := by
  rw [sample,scene,←run_add]
  constructor
  · intro f
    have p := (verdict a).mp ⟨_,f⟩
    have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    rcases Nat.lt_or_eq_of_le h with l|l
    · exact False.elim ((yes p).2 _ (by omega) f)
    rw [l];exact (a.first p).2
  intro m
  have p : a.hit := Classical.byContradiction (fun q => a.quiet q _ m)
  have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
  have k : a.testAt≤j := Nat.le_of_not_gt (fun u => a.live _ u m)
  rw [Nat.le_antisymm h k]
  exact (yes p).1

theorem persists {t : Nat} (a : Bank) (p : Clear (layout a) t) :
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

theorem candidate (a : Bank) : gate a a.testAt 2=decide a.hit := by
  have u := carries (a:=a) (j:=a.testAt) a.live a.candidate.1
  exact Option.some.inj (u.symm.trans a.candidate.2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
