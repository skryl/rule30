import Rule30.WatchHeadCanalTripleScope

/-! On the pair with a real earlier append, changing only the
third data ray at tick eight can switch either branch. The same
ray at its own head visit has lost this control. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple

private def bit (c v : Bool) (z : Nat) := if c=v then z ^^^ 2^55 else z
private def endpoint (c v : Bool) (t z : Nat) :=
  if v then inspect sleeps 174 t (bit c v z) else inspect sends 172 t (bit c v z)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ c v : Bool,
    inspect (endpoint c v) 8 0 (fuel false true c)=true := by decide +kernel

def early (n : Nat) (c v : Bool) :=
  trial (run (board n false true c) 8) (site n+56) v

variable (n h : Nat) (c v : Bool)

theorem sample : run (board n false true c) 8 (site n+56)=(!c) := by
  have g := (installed n false true c).run 8 0
  rw [show site n+56=site n+48+↑(8:Nat)+↑(0:Nat) by omega]
  exact g.trans (by cases c <;> decide +kernel)

private theorem switched :
    ∃ z, early n c v=lay (site n) 8 z ∧
      (if v then inspect sleeps 174 8 z else inspect sends 172 8 z)=true := by
  obtain ⟨_,z,h,e⟩ := inspected (checked c v) (site n)
  refine ⟨bit c v z,?_,h⟩
  change run (board n false true c) 8=lay (site n) 8 z at e
  by_cases q : c=v
  · subst v
    have f : early n c c=flip (run (board n false true c) 8) (site n+56) := by
      rw [early,flip,sample,Bool.not_not]
    rw [f,e,bit,if_pos rfl,show site n+56=site n+1+↑(55:Nat) by omega,complement]
  have f : v=(!c) := by cases c <;> cases v <;> simp_all
  rw [early,bit,if_neg q,f,←sample n c,identity,e]

theorem earlyOn : Watched.Control.First (early n c false) (172+129*n) := by
  obtain ⟨z,e,g⟩ := switched n c false
  rw [e]
  exact fires (deliver (signal g _).1 (signal g _).2 n).1

theorem earlyOff : ¬Watched.alarm.eventually (early n c true) := by
  obtain ⟨z,e,g⟩ := switched n c true
  rw [e]
  exact Canal.absent (silent g _)

theorem contrast :
    let n := span h
    let t := 32*age h true
    let i := site n+48+↑t
    let y := run (board n false true c) t
    run (board n false true c) 8 (site n+56)=(!c) ∧ y i=(!c) ∧
    (Watched.alarm.eventually (early n c v) ↔ v=false) ∧
    (Watched.alarm.eventually (trial y i v) ↔ c=true) := by
  intro n t i y
  have q := laterProbe h true c v
  refine ⟨sample _ _,q.1,?_,q.2⟩
  cases v
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(earlyOn n c).1⟩⟩
  exact iff_of_false (earlyOff n c) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
