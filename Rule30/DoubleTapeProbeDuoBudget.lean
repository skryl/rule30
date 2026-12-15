import Rule30.DoubleTapeProbeDuoMachine

/-! One chronological instruction takes strictly fewer than 14C
visits of 256 ticks each, including the initial two calibration
and measurement passes. A change of direction uses a single pin
edit at a measured full zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

def Leg (s r : Store) :=
  ∃ t, 2*capacity s≤t ∧ t<14*capacity s ∧
    (r.mem=advance s.mem t ∨
      ∃ u, 0<u ∧ u<t ∧
      let w := advance s.mem u
      let v := setPin w (!pin w)
      test w (size s)=true ∧ (∀ j, v.cells j≠w.cells j ↔ j= -1) ∧
      r.mem=advance v (t-u))

variable {s r : Store} {u v : Nat} {b : Bool} {Q : Type}

theorem Leg.motion (h : Valid s.mem) (a : u≤capacity s)
    (l : 2*capacity s≤v) (m : v≤6*capacity s)
    (e : r.mem=advance (Duo.motion s b u) v) : Leg s r := by
  let z := observe s.mem (size s)
  have g : Valid z := (observe.ready h _).1
  have cp : 8≤capacity s := radix.min _
  unfold Duo.motion orient turn at e
  split at e
  · refine ⟨2*capacity s+u+v,by omega,by omega,Or.inl ?_⟩
    rw [advance.add,advance.add]
    exact e
  let n := size s
  let f := 2*capacity s + length z n
  let d := length (cross z n) n + wait z n + u + v
  have wa : wait z n<capacity s := wait.lt ..
  have wb : wait (cross z n) n<capacity s := wait.lt ..
  have fa : f=2*capacity s+(capacity s+wait z n) := rfl
  have da : d=capacity s+wait (cross z n) n+wait z n+u+v := rfl
  have w : advance s.mem f=stop z n := advance.add ..
  refine ⟨f+d,by omega,by omega,Or.inr ⟨f,by omega,by omega,?_⟩⟩
  rw [w,show f+d-f=d by omega]
  have st := g.stop n
  refine ⟨st.2.2,?_,?_⟩
  · intro j
    rw [setPin.single st.1]
    simp
  rw [st.2.1]
  unfold d
  rw [advance.add,advance.add,advance.add]
  exact e

theorem Leg.pause (s : Store) : Leg s (Duo.pause s) := by
  have := base.le s
  have := base.min s
  exact ⟨2*capacity s,by omega,by omega,Or.inl rfl⟩

theorem Leg.finish (h : Valid s.mem) (b : Bool) (a : u≤capacity s) :
    Leg s (Duo.finish s (Duo.motion s b u)) :=
  Leg.motion (b:=b) (v:=2*capacity s) h a (by omega) (by omega) rfl

theorem Leg.largeX (h : Valid s.mem) (a : 1≤capacity s) :
    Leg s (Duo.largeX s (Duo.motion s true 1)) := by
  let z := Duo.motion s true 1
  let v := length z (size s+1)+(2*tail s z-base s)
  have w := wait.lt z (size s+1)
  rw [radix.double,←show capacity s=radix (size s) from rfl] at w
  have eq : v=capacity s*2+wait z (size s+1)+(2*tail s z-base s) := by
    unfold v length
    rw [radix.double]
    rfl
  have ub : tail s z≤capacity s := Nat.sub_le ..
  refine Leg.motion (b:=true) (v:=v) h a (by omega) (by omega) ?_
  unfold v
  rw [advance.add]
  rfl

theorem Leg.largeY (h : Valid s.mem) :
    Leg s (Duo.largeY s (Duo.motion s true (base s))) := by
  let z := Duo.motion s true (base s)
  let v := (if extra z (size s) then 3*capacity s else 2*capacity s)+capacity s
  have t : 2*capacity s≤v ∧ v≤6*capacity s := by unfold v;split <;> omega
  refine Leg.motion (b:=true) h (base.le s) t.1 t.2 ?_
  change advance (grow z (size s)) (capacity s)=advance z v
  unfold v
  rw [advance.add,cycles]
  rfl

theorem Leg.command (h : Valid s.mem) (i : Two.Instr Q) :
    Leg s (Duo.command s i) := by
  have a : 1≤capacity s := by have := base.le s;have := base.min s;omega
  cases i <;> rw [Duo.command]
  · rw [incX]
    split
    · exact Leg.largeX h a
    exact Leg.finish h true a
  · rw [incY]
    split
    · exact Leg.largeY h
    exact Leg.finish h true (base.le _)
  · rw [decX]
    split
    · exact Leg.pause _
    exact Leg.finish h false a
  · rw [decY]
    split
    · exact Leg.pause _
    exact Leg.finish h false (base.le _)
  exact Leg.pause _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
