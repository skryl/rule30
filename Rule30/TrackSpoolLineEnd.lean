import Rule30.TrackSpoolLineAlarm

/-! An optional physical end mark. Start at the first rank instead
of 30 ticks earlier, leaving room for a common rightmost defect.
It carries width irrespective of the data bit. The deadline
comparison still holds. This version makes no promise of permanent
silence after a live deadline. -/
namespace Rule30.TrackSpool.Line
open DoubleRelay.Bobbin
set_option Elab.async false

def marked (d : Nat) (b : Bool) :=
  Window.setAt (Front.initial (center d-10) b) (center d+30) false
def date (d k : Nat) (y : Bool) := clock d k y-30
def horizon (d : Nat) := deadline d-30

theorem beginning (d : Nat) (b : Bool) : Depth.poised (marked d b) (center d) 0 b := by
  have e : Front.edge (center d) 0=center d-10 := by
    simp [Front.edge,Front.age]
  have f : Front.base (center d) 0=center d+30 := by
    simp [Front.base,Front.stamp,Front.age]
  rw [Depth.poised,e,f]
  constructor
  · intro i l
    rw [marked,Window.setAt,if_neg (by omega),Front.initial,Window.setAt,if_neg (by omega),
      Pulse.base,Pulse.base]
    apply decide_eq_decide.mpr
    omega
  have p := (Front.installed (center d-10) b).1
  have g (i : Int) (a : i≤2) :
      Pulse.atSite (marked d b) (center d-10) i=
        Pulse.atSite (Front.initial (center d-10) b) (center d-10) i := by
    rw [Pulse.atSite,marked,Window.setAt,if_neg (by omega)]
    rfl
  constructor
  · intro i l
    rw [g _ (by omega),p.left i l]
  · rw [g _ (by decide)];exact p.value
  · rw [g _ (by decide)];exact p.wall
  simp (disch:=decide) only [g]
  exact p.rail

theorem held (d k : Nat) (b y : Bool) :
    Field (run (marked d b) (date d k y)) (center d) (scale d k) y b := by
  have g := Depth.later (beginning d b) (Nat.zero_le (index d k y))
  refine ⟨g.1.1,fun i h l => g.2 i ?_ l⟩
  have s := (sizes d k).1
  unfold low at h;split at h <;> omega

theorem allDates (d k : Nat) (b y : Bool) :
    read (run (marked d b) (date d k y)) (center d) d k y=
      iterateSource CTS.next (source d b) (Code.elapsed (source d b) (2*k+y.toNat)) := by
  rw [Code.source];exact picture (held _ _ _ _)

theorem test (d : Nat) (b : Bool) : Verdict (marked d b) (horizon d) b := by
  have g := (beginning d b).2
  have h := Front.positive (target d)
  let m := 10*(Front.age (target d)-1)
  rw [show Front.edge (center d) 0=↑m+2 by unfold center Front.edge m;rw [Front.age];omega] at g
  rw [show horizon d=3*m by change 30*Front.age (target d)-30=3*m;unfold m;omega]
  exact prediction g

theorem bounded (d : Nat) (b : Bool) :
    (∃ t≤horizon d,Lanes.signal.fires (run (marked d b) t)) ↔
      Halts CTS.next CTS.halted (source d b) := by
  rw [halt]
  have g := test d b
  constructor
  · rintro ⟨t,h,l⟩
    have p := (Lanes.detects _).mp l
    rcases Nat.eq_or_lt_of_le h with rfl|q
    · exact g.2.mp p
    exact False.elim (g.1 t q p)
  exact fun h => ⟨_,Nat.le_refl _,(Lanes.detects _).mpr (g.2.mpr h)⟩

theorem terminal (d : Nat) (b : Bool) :
    Lanes.signal.fires (run (marked d b) (horizon d)) ↔
    (read (run (marked d b) (horizon d)) (center d) d (stop d) false).tape=[] := by
  have h := picture (held d (stop d) b false)
  change read (run (marked d b) (horizon d)) _ d (stop d) false=_ at h
  rw [Lanes.detects,(test d b).2,h,empty,and_iff_left (Nat.le_refl _)]

end Rule30.TrackSpool.Line
