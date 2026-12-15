import Rule30.DoubleRelayWatchColumn

/-!
A scheduled raw bit is read at a moving ray. The two-site-in-time
test and the spatial test both start at tick zero. The late version
also applies when a physical bit has just been edited.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare

def alarm : Detector := ⟨1,[false,false,false],by decide⟩

theorem fires (x : Row) : alarm.fires x ↔ Column.triple x := by
  constructor
  · intro g
    exact ⟨g ⟨0,by decide⟩,g ⟨1,by decide⟩,g ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ i
  have m : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases m i with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

structure Report (x : Row) (b : Bool) (d : Nat) : Prop where
  early : ∀ i<d, ¬Column.pair x i
  hears : Column.detects x ↔ b=true
  sound : b=true → Column.initialPair x d ∧ alarm.fires (run x d)

variable {x : Row} {t d u : Nat} {b : Bool}

theorem Report.quiet (r : Report x b d) (i : Nat) (l : i<d) :
    ¬alarm.fires (run x i) :=
  fun h => r.early i l (Column.impliesPair ((fires _).mp h))

theorem Report.ever (r : Report x b d) : alarm.eventually x ↔ b=true := by
  constructor
  · rintro ⟨t,h⟩
    exact r.hears.mp ⟨t,Column.impliesPair ((fires _).mp h)⟩
  exact fun h => ⟨_,(r.sound h).2⟩

theorem Report.after (r : Report x b d) (l : u≤d) : Report (run x u) b (d-u) := by
  have m (j : Nat) : Column.pair (run x u) j ↔ Column.pair x (u+j) := by
    rw [Column.pair,Column.pair,←run_add,←run_add,Nat.add_assoc]
  have e (j : Nat) (p : j<d-u) : ¬Column.pair (run x u) j :=
    fun h => r.early _ (by omega) ((m j).mp h)
  have a (p : b=true) : Column.pair (run x u) (d-u) := by
    rw [m,Nat.add_sub_of_le l]
    exact (r.sound p).1.1
  refine ⟨e,⟨?_,fun p => ⟨_,a p⟩⟩,?_⟩
  · rintro ⟨j,h⟩;exact r.hears.mp ⟨_,(m j).mp h⟩
  intro p
  rw [←run_add,Nat.add_sub_of_le l]
  exact ⟨⟨a p,e⟩,(r.sound p).2⟩

theorem result (h : Key.Open (run x t) (index t) true) :
    Report x (run x t (pin t)) (date t) := by
  have r := armed h
  have z := Key.starting r.1
  have a : Column.detects x ↔ run x t (pin t)=true :=
    (Column.equivalence r).trans (Key.exact z h)
  have p (u : run x t (pin t)=true) : Column.initialPair x (date t) := by
    apply Column.complete r
    rw [show date t+2=t+3+26*(index t+2) by unfold date lag;omega]
    exact Key.sent z h u
  exact ⟨fun i l e => (p (a.mp ⟨i,e⟩)).2 i l e,a,
    fun v => ⟨p v,(fires _).mpr (Column.zeros r (p v))⟩⟩

def Blank (x : Row) := ∃ j, ∀ i≥j,x i=false

theorem late (b : Blank x) (l : u≤t) (h : Key.Open (run x u) (index t) true) :
    Report x (run x u (pin t)) (u+lag t) := by
  obtain ⟨j,p⟩ := b
  let z := Back.prepare x j (t-u)
  have a : run z (t-u)=x := (Back.earlier p _).1
  have e : run z t=run x u := by
    conv => lhs;rw [←Nat.sub_add_cancel l,run_add,a]
  have r : Key.Open (run z t) (index t) true := e.symm ▸ h
  have g := (result r).after (u:=t-u) (by unfold date;omega)
  rwa [a,e,show date t-(t-u)=u+lag t by unfold date;omega] at g

theorem altered (b : Blank x) (l : u≤t)
    (h : Key.Open (run x u) (index t) true) (v : Row)
    (a : Blank v) (e : ∀ j<pin t, run v u j=run x u j) :
    Report x (run x u (pin t)) (u+lag t) ∧ Report v (run v u (pin t)) (u+lag t) :=
  ⟨late b l h,late a l (Key.preserved h e)⟩

end Rule30.Two.Feedback.Five.Watch.Window
