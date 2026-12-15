import Rule30.WatchHeadTwinWrite

/-! A fixed nine-cell detector. Before the final Queue, 01 can
already occur. Once the terminal receiver has its left wall, a
first 01 at phase zero automatically has the seven guard cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin

def alarm : Detector := ⟨-7,[false,false,false,true,false,true,true,false,true],by decide⟩

theorem refines {x : Row} (h : alarm.fires x) : Watched.alarm.fires x :=
  (Watched.alarm_iff x).mpr ⟨h ⟨7,by decide⟩,h ⟨8,by decide⟩⟩

private theorem border (t : Nat) (b : Bool)
    (h : ¬(Watched.Control.ground t 0=false ∧ b=true)) :
    localRule (Watched.Control.ground t 1) (Watched.Control.ground t 0) b=
      Watched.Control.ground (t+1) 0 := by
  have z : ∀ i : Fin 10, ∀ c : Bool,
      ¬(Watched.Control.ground i.val 0=false ∧ c=true) →
      localRule (Watched.Control.ground i.val 1) (Watched.Control.ground i.val 0) c=
        Watched.Control.ground (i.val+1) 0 := by decide +kernel
  have e := z ⟨t%10,by omega⟩ b
  simp only [Watched.Control.ground,Watched.Control.field,Nat.mod_mod,
    show (t%10+1)%10=(t+1)%10 by omega] at e
  exact e h

private theorem intact {x : Row} (h : Tail x 0) (t : Nat)
    (f : ∀ j<t, ¬Watched.alarm.fires (run x j)) (i : Nat) :
    run x t (0-↑i)=Watched.Control.ground t i := by
  induction t generalizing i with
  | zero => exact h _
  | succ t ih =>
    have a (k : Nat) := ih (fun j l => f j (by omega)) k
    cases i with
    | succ i =>
      rw [run,Rule30.step,show (0:Int)-↑(i+1:Nat)-1=0-↑(i+2:Nat) by omega,
        show (0:Int)-↑(i+1:Nat)+1=0-↑i by omega,a,a,a,rule]
    | zero =>
      have u : run x t 0=Watched.Control.ground t 0 := by simpa using a 0
      have v : run x t (-1)=Watched.Control.ground t 1 := a 1
      have g := f t (by omega)
      rw [Watched.alarm_iff,u] at g
      change Rule30.step (run x t) 0=_
      change localRule (run x t (-1)) (run x t 0) (run x t 1)=_
      rw [v,u,border _ _ g]

def FirstHit (x : Row) (t : Nat) :=
  alarm.fires (run x t) ∧ ∀ j<t, ¬alarm.fires (run x j)

theorem terminal (p : Key) (h : yes p=true) : FirstHit (start p) (stamp p) := by
  have v := (pulse p).2
  rw [outcome,h,if_pos rfl] at v
  have e (i : Nat) : run (start p) (stamp p) (0-↑i)=Watched.Control.ground 0 i := by
    rw [intact (wall p) _ v.2,Watched.Control.ground,Watched.Control.ground,
      Watched.Control.field,Watched.Control.field,show stamp p%10=0 by
        rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide]
  refine ⟨?_,fun j l g => v.2 _ l (refines g)⟩
  rintro ⟨i,l⟩
  change i<9 at l
  match i with
  | 0 => exact e 7
  | 1 => exact e 6
  | 2 => exact e 5
  | 3 => exact e 4
  | 4 => exact e 3
  | 5 => exact e 2
  | 6 => exact e 1
  | 7 => exact e 0
  | 8 => exact ((Watched.alarm_iff _).mp v.1).2
  | _+9 => omega

theorem quiet (p : Key) (h : yes p=false) : ¬alarm.eventually (start p) := by
  have v := (pulse p).2
  rw [outcome,h,if_neg (by decide)] at v
  rintro ⟨j,f⟩
  exact v ⟨_,refines f⟩

theorem diagnostic (p : Key) (h : yes p=true) (b : Bool) :
    alarm.eventually (trial (run (start p) (write p)) (48+↑(write p)) b) ↔ b=true := by
  have e := (firstWrite p h).2.2.2
  cases b
  · have q : trial (run (start p) (write p)) (48+↑(write p)) false=changed p := by
      rw [changed,flip,e];rfl
    rw [q]
    exact iff_of_false (by rintro ⟨j,f⟩;exact suppression p h ⟨_,refines f⟩) (by decide)
  rw [←e,identity]
  have l : write p≤stamp p := by
    rcases p with ⟨a,c⟩;cases a <;> cases c <;> decide
  exact ⟨fun _ => rfl,fun _ => ⟨stamp p-write p,by
    rw [←run_add,Nat.add_sub_of_le l];exact (terminal p h).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
