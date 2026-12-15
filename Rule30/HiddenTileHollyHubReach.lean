import Rule30.HiddenTileHollyHubExample

/-! Three simultaneous physical arrivals and the memory of the
particular carry gate are distinct quantities. The latter needs
exactly the position of the rightmost one (or zero for none).
The older slots are still read, but cannot affect a later write. -/
namespace Rule30.HiddenTile.Holly.Home.Hub

abbrev Position := Fin 4

def pos (i : Value) : Position :=
  if third i then 3 else if second i then 2 else if first i then 1 else 0

def fresh (o : Op) (r : Position) := o.mask ^^ (o.carry && decide (r=1))
def advance (o : Op) (r : Position) : Position :=
  if fresh o r then 3 else ⟨r.val-1,by omega⟩

theorem enough (i : Value) (c d : Bool) :
    item ⟨c,d⟩ i=fresh ⟨c,d⟩ (pos i) ∧
      pos (next ⟨c,d⟩ i)=advance ⟨c,d⟩ (pos i) := by
  decide +revert +kernel

theorem zero (i : Value) : pos i=0 ↔ i=4 := by decide +revert +kernel

variable {x y : Row} {i j : Value} {p : Program} {n : Nat}

theorem history (h : pos i=pos j) (p : Program) (n k : Nat) :
    pos (state (maps p) n i k)=pos (state (maps p) n j k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [state,state,maps]
    cases p (n+k) with
    | mk c d => rw [(enough _ c d).2,(enough _ c d).2,ih]

theorem samePins (g : Ready x p n i) (a : Ready y p n j) (h : pos i=pos j) (k : Nat) :
    pin x k=pin y k := by
  rw [g.arrival,a.arrival]
  cases p (n+k) with
  | mk c d => rw [(enough _ c d).1,(enough _ c d).1,history h]

theorem sameAlarm (g : Ready x p n i) (a : Ready y p n j) (h : pos i=pos j) (t : Nat) :
    run x t sensor=run y t sensor ∧ (found x t ↔ found y t) ∧
      (detector.fires (run x t) ↔ detector.fires (run y t)) := by
  have e (k : Nat) : state (maps p) n i k=4 ↔ state (maps p) n j k=4 := by
    rw [←zero,←zero,history h]
  constructor
  · apply Decidable.byContradiction
    intro q
    have z := (g.compare a t).mp q
    simp [ne_eq,e] at z
  simp only [g.vertical,a.vertical,g.spatial,a.spatial,e,iff_self,and_self]

theorem westShield {b : Int} (l : ∀s,s<b → x s=y s)
    (e : ∀u,u≤n → run x u b=run y u b) {t : Nat} (a : t≤n) :
    ∀s,s≤b → run x t s=run y t s := by
  induction t with
  | zero =>
    intro s d
    by_cases w : s=b
    · rw [w];exact e _ a
    exact l _ (by omega)
  | succ t ih =>
    intro s d
    by_cases w : s=b
    · rw [w];exact e _ a
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
      ih (by omega) _ (by omega)]

theorem sameWestward (g : Ready x p n i) (a : Ready y p n j) (h : pos i=pos j)
    (t : Nat) (s : Int) (b : s≤sensor) : run x t s=run y t s := by
  apply westShield (n:=t) _ (fun u _ => (sameAlarm g a h u).1) (by omega) _ b
  intro k l
  rw [g.base _ (by unfold sensor at *;omega),a.base _ (by unfold sensor at *;omega)]

theorem sameSlots (g : Ready x p n i) (a : Ready y p n j) (h : pos i=pos j) (k : Nat) :
    head x (k+2)=head y (k+2) ∧ waiting x (k+2)=waiting y (k+2) ∧
      pending x (k+2)=pending y (k+2) := by
  have last (u v : Value) (h : pos u=pos v) : third u=third v := by
    revert h;decide +revert +kernel
  rw [(g.action (k+1)).1,(a.action (k+1)).1,(g.action k).2.1,(a.action k).2.1,
    (g.action (k+1)).2.1,(a.action (k+1)).2.1,(g.action k).2.2,(a.action k).2.2,
    (g.action (k+1)).2.2,(a.action (k+1)).2.2,samePins g a h,samePins g a h,
    (g.digits k).2.2,(a.digits k).2.2,last _ _ (history h _ _ _)]
  exact ⟨rfl,rfl,rfl⟩

def cycle : Program := fun _ => ⟨true,false⟩

theorem distinguish (g : Ready x cycle 0 i) :
    pin x 0=decide (pos i=1) ∧ pin x 1=decide (pos i=2) ∧
      pin x 2=decide (pos i=3) := by
  rw [g.arrival,g.arrival,g.arrival]
  exact (by decide +kernel : ∀v : Value,
    item (cycle 0) (state (maps cycle) 0 v 0)=decide (pos v=1) ∧
    item (cycle 1) (state (maps cycle) 0 v 1)=decide (pos v=2) ∧
    item (cycle 2) (state (maps cycle) 0 v 2)=decide (pos v=3)) _

theorem minimal (g : Ready x cycle 0 i) (a : Ready y cycle 0 j) :
    (∀k,pin x k=pin y k) ↔ pos i=pos j := by
  refine ⟨fun e => ?_,fun h => samePins g a h⟩
  have z : pin x 0=pin y 0 ∧ pin x 1=pin y 1 ∧ pin x 2=pin y 2 := ⟨e _,e _,e _⟩
  rw [(distinguish g).1,(distinguish a).1,(distinguish g).2.1,(distinguish a).2.1,
    (distinguish g).2.2,(distinguish a).2.2] at z
  exact (by decide +kernel : ∀r s : Position, decide (r=1)=decide (s=1) ∧
    decide (r=2)=decide (s=2) ∧ decide (r=3)=decide (s=3) → r=s) _ _ z

theorem beforeMiss (g : Ready x p n i) (a : Ready y p n j) {t : Nat}
    (z : ∀k,mark k≤t → (state (maps p) n i k=4 ↔ state (maps p) n j k=4))
    (s : Int) (b : s≤sensor) : run x t s=run y t s := by
  apply westShield (n:=t) _ _ (by omega) _ b
  · intro k l
    rw [g.base _ (by unfold sensor at *;omega),a.base _ (by unfold sensor at *;omega)]
  intro u l
  apply Decidable.byContradiction
  intro q
  obtain ⟨e,d⟩ := (g.compare a u).mp q
  have w : mark (u/period)=u := by
    rw [mark,←e,Nat.div_add_mod]
  have h := z (u/period) (by omega)
  simp [ne_eq,h] at d

end Rule30.HiddenTile.Holly.Home.Hub
