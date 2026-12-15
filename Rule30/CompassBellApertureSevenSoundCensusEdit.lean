import Rule30.CompassBellApertureSevenSoundCensusSim

/-! Remove just the true empty-tape cell. This erases every
empty parse, restores both rhythms forever and silences the
receivers. The same one-cell edit can also introduce a report on the
paired input whose filter accepts but selector is wrong. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open SparseTag (Bits)

def edited (v : Bits) (b : Bool) := Canal.Fork.cut (clock v b) (site v.length) (time v)

variable (v : Bits) (b : Bool)

theorem flip :
    edited v b=flipCell (run (physical v b) (time v)) (pin v) := by
  rw [edited,Canal.Fork.cut,position,(seed _ _).2]

theorem single (i : Int) :
    edited v b i≠run (code.row (b::v)) (time v) i ↔ i=pin v := by
  by_cases h : i=pin v <;> simp [encoded,flip,flipCell,Tower.trial,h]

theorem erasedEarly (h : Power (number v b)) {t : Nat} (l : t≤time v) (k : Nat) :
    let c := clock v b
    c.parse (Canal.Fork.viewed c (site v.length) t (time v-t)) k []=false := by
  let c := clock v b
  have m := Canal.Fork.contrast (c:=c) (r:=3*index v.length+2) (m:=wait v)
    (t:=t) (d:=time v-t) (by rw [Nat.add_sub_of_le l];unfold c;rw [speed,time])
  apply Bool.eq_false_iff.mpr
  intro a
  have u := ForwardLoom.Glass.address (trueEmpty v b h) a (fun r b =>
    m.2 _ (Int.lt_trans (c.decrease (3*index v.length+1)) b))
  subst k
  have g := localAt v b (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired (trueEmpty v b h)).symm)

theorem erased (h : Power (number v b)) (k : Nat) :
    let c := clock v b
    c.parse (Canal.Fork.viewed c (site v.length) (time v) 0) k []=false := by
  have g := erasedEarly v b h (Nat.le_refl _) k
  rw [Nat.sub_self] at g
  exact g

theorem switched :
    ∃y,run y (time v)=edited v b ∧
      Shell.At y (release v) (offset v)
        ((!signal v b) && (filter v.length).eval (input v)) := by
  obtain ⟨y,e,h⟩ := RelayGate.reroute (f:=filter v.length) (v:=input v) (readyAt v b)
  rw [show RelayGate.count (filter v.length)=sizeAt v.length from rfl] at e h
  rw [contact] at h
  refine ⟨view y (offset v),?_,?_⟩
  · rw [Sound.live,e,flip,physical,Sound.live]
    funext i
    rw [RelayGate.edited,view,flipCell,flipCell,Tower.trial,Tower.trial,view,view,pin,
      Int.add_sub_cancel]
    split <;> split <;> first | rfl | omega
  have g := Shell.across h (offset v)
  rw [Nat.zero_add] at g
  exact g

theorem exactFlip :
    ∃y,run y (time v)=edited v b ∧
      Shell.At y (release v) (offset v) (answer v (!b)) := by
  obtain ⟨y,e,h⟩ := switched v b
  have g : (!signal v b)=signal v (!b) := by
    by_cases u : b=parity v
    · rw [u,matched,mismatched];rfl
    rw [Bool.eq_not_of_ne u,mismatched,Bool.not_not,matched];rfl
  rw [g] at h
  exact ⟨y,e,h⟩

theorem muted (h : ¬Power (number v (!b))) :
    let x := edited v b
    Landing.InPhase x (time v) ∧ ¬alarmBit.eventually x ∧ ¬Two.alarm.eventually x := by
  obtain ⟨y,e,g⟩ := exactFlip v b
  rw [Bool.eq_false_iff.mpr (fun z => h ((calibrated v (!b)).mp z))] at g
  have p := Shell.silent g
  rw [←e]
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [←run_add];exact p _
  · rintro ⟨i,a⟩
    rw [←run_add] at a
    exact p.safe.1 ⟨_,a⟩
  rintro ⟨i,a⟩
  rw [←run_add] at a
  exact Bool.false_ne_true ((Two.output g).1.mp ⟨_,a⟩)

theorem induced (h : Power (number v (!b))) :
    let x := edited v b
    let d := firstLoss v-time v
    alarmBit.fires (run x d) ∧ (∀i<d,face (run x i)=beat (time v+i)) ∧
      Two.alarm.fires (run x (d+98)) := by
  obtain ⟨y,e,g⟩ := exactFlip v b
  rw [(calibrated v (!b)).mpr h] at g
  have p := Shell.broken g
  have q := Two.direct g
  have a := delayed v
  rw [←e]
  dsimp only
  refine ⟨?_,fun i l => ?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega)];exact p.first.1
  · rw [←run_add];exact p.before _ (by unfold firstLoss at *;omega)
  rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)];exact q.now

theorem prevents (h : Power (number v b)) :
    let x := edited v b
    Landing.InPhase x (time v) ∧ ¬alarmBit.eventually x ∧ ¬Two.alarm.eventually x := by
  apply muted
  intro g
  have u := (evenCount v (!b) g).trans (evenCount v b h).symm
  cases b <;> contradiction

private theorem future {y : Row} {t m : Nat} (h : Shell.At y t m false) (u : Nat) :
    Landing.InPhase (run y u) u ∧ Two.QuietBoth (run y u) u ∧ ¬alarmBit.eventually (run y u) := by
  have r := Shell.silent h
  have p := Two.silentInput h
  have q := Echo.continued (Shell.start h) r
  have a := p.safe (Two.initial (Shell.start h))
  refine ⟨fun i => by rw [←run_add];exact r _,⟨fun i => ?_,?_,?_,?_,?_⟩,?_⟩
  · rw [←run_add];exact ⟨p _,q _⟩
  · rintro ⟨i,g⟩;rw [←run_add] at g;exact a.1 ⟨_,g⟩
  · rintro ⟨i,g⟩;rw [←run_add] at g;exact Echo.safe q ⟨_,g⟩
  · rintro ⟨i,g⟩;rw [←run_add] at g;exact a.2.2 ⟨_,g⟩
  · rintro ⟨i,g⟩;rw [←run_add] at g;exact Echo.absent q ⟨_,g⟩
  rintro ⟨i,g⟩;rw [←run_add] at g;exact r.safe.1 ⟨_,g⟩

theorem restores (h : Power (number v b)) (j : Nat) :
    let x := view (edited v b) j
    Landing.InPhase x (time v) ∧ Two.QuietBoth x (time v) ∧ ¬alarmBit.eventually x := by
  obtain ⟨y,e,g⟩ := switched v b
  rw [(Census.select v b).mpr (evenCount v b h),Bool.not_true,Bool.false_and] at g
  have z := future (Shell.across g j) (time v)
  rwa [Sound.live,e] at z

theorem reversed :
    (alarmBit.eventually (edited v b) ↔ Power (number v (!b))) ∧
    (Two.alarm.eventually (edited v b) ↔ Power (number v (!b))) := by
  by_cases h : Power (number v (!b))
  · have u := induced v b h
    exact ⟨iff_of_true ⟨_,u.1⟩ h,iff_of_true ⟨_,u.2.2⟩ h⟩
  have u := muted v b h
  exact ⟨iff_of_false u.2.1 h,iff_of_false u.2.2 h⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Census
