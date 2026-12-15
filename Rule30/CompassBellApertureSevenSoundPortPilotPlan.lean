import Rule30.CompassBellApertureSevenSoundPortPilotFold
import Rule30.CompassQueueFlareFocusPath

/-! Every metered generation ends on a genuine source boundary.
After exhaustion, all deeper plans agree exactly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open CTS (Program halted)
open Flare.Focus
open Latch

structure Accurate (p : Program) (w : Word) (s : Job) : Prop where
  real : Path.live p w s.index
  equation : Queue.launch 0 w+s.age=Queue.launch (3*s.index) (Path.state p w s.index).tape
  feed : s.feed=read (Path.state p w s.index).tape

variable {p : Program} {w : Word} {s : Job}

theorem Accurate.elapsed (g : Accurate p w s) : s.age=Path.elapsed p w s.index :=
  Nat.add_left_cancel (g.equation.trans (Path.reaches g.real).2.symm)

theorem Accurate.state (g : Accurate p w s) :
    Path.state p w s.index=Scan.state p (3*s.index) (Path.state p w s.index).tape := by
  rw [Scan.state,←(Path.reaches g.real).1]

theorem running (p : Program) (j : Nat) (u v : Word) (i : Nat) (l : i<u.length) :
    ¬halted (iterateSource CTS.next (Scan.state p j (u++v)) i) := by
  induction u generalizing i j v with
  | nil => simp at l
  | cons a u ih =>
    cases i with
    | zero => simp [halted,iterateSource,Scan.state]
    | succ i =>
      rw [iterateSource,Scan.consume]
      exact ih _ _ _ (by simpa using l)

theorem extended {k : Nat} (h : Path.live p w k) :
    Path.live p w (k+(Path.state p w k).tape.length) := by
  intro i l
  by_cases a : i<k
  · exact h i a
  have g := running p (3*k) (Path.state p w k).tape [] (i-k) (by omega)
  rw [List.append_nil,Scan.state,←(Path.reaches h).1] at g
  rw [Path.state,show i=k+(i-k) by omega,Path.plus]
  exact g

theorem reached {k : Nat} (h : Path.live p w k) :
    let v := (Path.state p w k).tape
    (Path.state p w (k+v.length)).tape=Scan.emitted p (3*k) v := by
  let v := (Path.state p w k).tape
  have g := Scan.reached p (3*k) v []
  rw [List.append_nil,List.nil_append,Scan.state,←(Path.reaches h).1] at g
  change (Path.state p w (k+v.length)).tape=_
  rw [Path.state,Path.plus]
  exact congrArg CTS.Config.tape g

theorem Accurate.more (g : Accurate p w s) : Accurate p w (next p s) := by
  let v := (Path.state p w s.index).tape
  have e : next p s=⟨s.index+v.length,s.age+Scan.span p (3*s.index) (limit (3*s.index) v) v,
      read (Scan.emitted p (3*s.index) v)⟩ := by
    rw [←extension]
    congr 1
    rw [←show s.feed=read v from g.feed]
  rw [e]
  refine ⟨extended g.real,?_,?_⟩
  · have q := Scan.runLength p (3*s.index) v []
    rw [List.append_nil,List.nil_append,show limit (3*s.index) v=3*(s.index+v.length) by
      unfold limit;omega] at q
    simp only [v,←Nat.add_assoc,g.equation,reached g.real]
    simp only [v,limit,Nat.mul_add] at q ⊢
    exact q
  simp only [v,reached g.real]

theorem accurate (p : Program) (w : Word) (d : Nat) : Accurate p w (plan p w d) := by
  induction d with
  | zero => exact ⟨fun _ l => by change _<0 at l;omega,rfl,rfl⟩
  | succ d ih => exact ih.more

theorem countStep (p : Program) (w : Word) (d : Nat) :
    let k := (plan p w d).index
    (plan p w (d+1)).index=k+(Path.state p w k).tape.length := by
  simp only [plan,next,(accurate p w d).feed,length]

theorem stable {d : Nat} (h : halted (Path.state p w (plan p w d).index)) :
    plan p w (d+1)=plan p w d := by
  let s := plan p w d
  have q : s.feed=read [] := (accurate p w d).feed.trans (congrArg read h)
  change next p s=s
  have g := extension p [] s.index s.age
  rw [←q] at g
  rw [show (⟨s.index,s.age,s.feed⟩:Job)=s from rfl] at g
  rw [g]
  simp only [Scan.span,Scan.emitted,←q,List.length_nil,Nat.add_zero]

theorem bulk (p : Program) (w : Word) (d : Nat) :
    d≤(plan p w d).index ∨ halted (Path.state p w (plan p w d).index) := by
  induction d with
  | zero => exact .inl (Nat.zero_le _)
  | succ d ih =>
    by_cases h : halted (Path.state p w (plan p w d).index)
    · exact .inr (by rw [stable h];exact h)
    have r := ih.resolve_right h
    have a : 0<(Path.state p w (plan p w d).index).tape.length :=
      List.length_pos_iff.mpr h
    left
    rw [countStep]
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
