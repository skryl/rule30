import Rule30.CompassBellCrestGridSeriesHistory

/-!
A later height cannot reappear. A negative signal leaves a
permanent physical lock. A positive signal must arrive sooner
than any first report of a larger fresh bank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port increasing separated synchronized)

variable {a b : Bank} {d t u i j : Nat}

theorem near (a : Bank) :
    Agree (board .gt (first a) (second a)) (layout a)
      (origin (min (first a) (second a))+533) := by
  intro i e
  have q := active a
  exact ((earliest .gt (first a) (second a)) _ e).symm.trans
    (front q.1 q.2 _ e)

theorem copyLock {x y : Row} {k c : Int} (p : Locked x k t) (g : Agree x y c)
    (l : k+11≤c) : Locked y k t := by
  obtain ⟨v,z,e,h⟩ := p
  refine ⟨g.lower v (by omega),z,e,?_⟩
  intro r b
  rw [←g _ (by omega),h _ b]

theorem stopped (a : Bank) (p : ¬a.hit) (l : 260≤d) :
    Locked (run (layout a) d) (origin (first a)) d := by
  have q := Nat.le_of_not_gt (mt (order a).mp p)
  have z := Compare.stopped q (d:=260) (Nat.le_refl _)
  have r := copyLock z ((near a).after 260) (by rw [Nat.min_eq_left q];omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction j with
  | zero => exact r
  | succ j ih => exact ih.step.2

theorem fresh (p : Clear (layout a) d) (e : run (layout a) d=layout b) : d=0 := by
  rcases age e with l|⟨h,y⟩
  · exact l
  have g := separated h
  have small : first a<min (first b) (second b) := by
    have v := Nat.lt_of_le_of_lt (increasing _ a.bound) g
    have w := Nat.lt_of_lt_of_le v (increasing _ (Nat.zero_le b.n))
    have q := Nat.lt_of_lt_of_le v (increasing _ (Nat.zero_le b.index))
    unfold first second;omega
  by_cases q : a.hit
  · have z := yes q
    have l : d≤13*a.testAt+11 := Nat.le_of_not_gt (fun u => p _ u z.1)
    have r : Watched.alarm.fires (run (layout b) (13*a.testAt+11-d)) := by
      rw [←e,←run_add,Nat.add_sub_of_le l];exact z.1
    have v := (verdict b).mp ⟨_,r⟩
    have o := (order a).mpr q
    have w : a.testAt<b.testAt := by
      rw [Bank.testAt,Bank.testAt,synchronized,synchronized]
      unfold second at *;omega
    exact False.elim ((yes v).2 _ (by omega) r)
  have z := stopped a q (d:=d) (by omega)
  rw [e] at z
  have v := copyLock z (show Agree (layout b) (board .gt (first b) (second b))
      (origin (min (first b) (second b))+533) from fun _ l => (near b _ l).symm)
    (by unfold origin;omega)
  exact False.elim (Compare.virgin _ _ _ _ v)

theorem ordered (p : Clear (layout a) t) (e : run (layout a) t=run (layout b) u)
    (l : u≤t) : a=b ∧ t=u := by
  have z := cancel (d:=t-u) (by rw [Nat.sub_add_cancel l];exact e :
    run (layout a) (t-u+u)=run (layout b) u)
  have k := fresh (fun _ h => p _ (by omega)) z
  rw [k,run] at z
  exact ⟨decode z,by omega⟩

theorem unique (p : Clear (layout a) t) (q : Clear (layout b) u)
    (e : run (layout a) t=run (layout b) u) : a=b ∧ t=u := by
  rcases Nat.le_total u t with l|l
  · exact ordered p e l
  obtain ⟨x,y⟩ := ordered q e.symm l
  exact ⟨x.symm,y.symm⟩

theorem identifies (p : ready a i) (q : ready b j) (e : scene a i=scene b j) :
    a=b ∧ i=j := by
  have x : Clear (layout a) (13*i) := fun _ l => prior p _ (by omega)
  have y : Clear (layout b) (13*j) := fun _ l => prior q _ (by omega)
  obtain ⟨g,w⟩ := unique x y e
  exact ⟨g,by omega⟩

theorem functional {x : Row} {s r : CTS.Config model.prog}
    (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identifies p q e
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
