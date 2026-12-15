import Rule30.CompassBellCrestGridSeriesActive

/-!
Every selected index contributes a defect at its own position.
Unselected indices coalesce at a common sentinel. A separate
defect represents the shared threshold. No priority calculation
enters the installer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port later increasing synchronized)

def ridge (m : Nat) (ns : List Nat) : Row := fun i =>
  if i=firstPort .gt m ∨ i∈ns.map (secondPort .gt) then !base i else base i

def first (a : Bank) := port a.h a.n
def second (a : Bank) := port a.h a.index
def sites (a : Bank) := a.stages.map (fun u => port a.h u.m)
def layout (a : Bank) := ridge (first a) (sites a)

variable {m n : Nat} {ns : List Nat} {a : Bank}

theorem active (a : Bank) : second a∈sites a ∧ ∀ i∈sites a,second a≤i := by
  obtain ⟨⟨v,e,g⟩,q⟩ := Bell.Crest.Scan.Split.Grid.Series.minimum (n:=a.n) (i:=0)
    (w:=a.mask) (h:=a.h) (by rw [Nat.zero_add,a.shape])
  rw [Nat.zero_add] at q g
  refine ⟨List.mem_map.mpr ⟨v,e,by rw [g];rfl⟩,?_⟩
  intro i s
  obtain ⟨u,w,rfl⟩ := List.mem_map.mp s
  exact increasing a.h (q u w)

theorem front (l : n∈ns) (g : ∀ v∈ns,n≤v) :
    Agree (lay (origin (min m n)) 0 (fuel .gt (which m n)))
      (ridge m ns) (origin (min m n)+533) := by
  intro i e
  have q : i∈ns.map (secondPort .gt) ↔ i=secondPort .gt n := by
    constructor
    · intro p
      obtain ⟨v,f,rfl⟩ := List.mem_map.mp p
      have b := g v f
      have y : 0<(ports .gt).2 := by decide
      rw [show v=n by unfold secondPort origin at *;omega]
    intro p;exact List.mem_map.mpr ⟨n,l,p.symm⟩
  rw [earliest .gt m n _ e,literal,ridge];simp only [q]

theorem classified (l : n∈ns) (g : ∀ v∈ns,n≤v) :
    Decision (ridge m ns) (decide (n<m)) (206+1677*min m n) := by
  obtain ⟨p,_,q,_⟩ := contact (front (m:=m) l g)
  have z := receive (lift p q)
  change Decision _ (result .gt m n) _
  rw [←evaluated]
  generalize which m n=s at *
  have t := (bounds .gt s false).1
  rw [duration,Nat.add_sub_of_le t] at z
  cases s <;> exact z

theorem order (a : Bank) : second a<first a ↔ a.hit :=
  ⟨fun e => Nat.lt_of_not_ge (fun g => Nat.not_le_of_gt e (increasing _ g)),Bell.Crest.Scan.Split.Grid.Series.later _⟩

theorem verdict (a : Bank) : Watched.alarm.eventually (layout a) ↔ a.hit := by
  rw [layout,(classified (m:=first a) (active a).1 (active a).2).event,
    decide_eq_true_eq,order]

theorem yes (p : a.hit) : Watched.Control.First (layout a) (13*a.testAt+11) := by
  have z := (order a).mpr p
  have e := classified (m:=first a) (active a).1 (active a).2
  rw [decide_eq_true z,show min (first a) (second a)=second a by omega] at e
  rw [show 13*a.testAt+11=206+1677*second a by
    rw [Bank.testAt,synchronized,second];omega]
  exact e

theorem west (a : Bank) : Lower (layout a) 0 0 := by
  intro i
  apply Eq.trans _ (intact 0 i)
  change layout a _=_
  rw [layout,ridge,if_neg]
  · rfl
  rintro (e|e)
  · unfold firstPort origin at e
    have := (offsets .gt).1;omega
  obtain ⟨_,_,e⟩ := List.mem_map.mp e
  unfold secondPort origin at e
  have := (offsets .gt).2.1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
