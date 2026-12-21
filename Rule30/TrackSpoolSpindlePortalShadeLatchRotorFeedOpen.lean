import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedBuffer
import Rule30.BobbinRelayRailTwinQuartetClosureForm

/-!
The synchronization interval can also deliver an arbitrary tape
that lacks pulse stability. Its initial preparation uses exactly
the scheduled arrival time. In particular no earlier operands are
needed to prepare a new eight-state program after the interval.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
open RingScan Carry Shadow.Control Counter Growth Race
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {x s : Tape} {n i t k : Nat} {a : Bool}

theorem successor (i : Nat) :
    Quartet.Closure.history (i+1)=Quartet.Closure.history i ++ [Lock.key i] := by
  have p : ∀j : Fin 15,pulse.take j.val ++ [Lock.key j.val]=pulse.take (j.val+1) := by
    decide +kernel
  have q := p ⟨i%15,by omega⟩
  change pulse.take (i%15) ++ [Lock.key (i%15)]=pulse.take (i%15+1) at q
  rw [show Lock.key (i%15)=Lock.key i by simp [Lock.key]] at q
  rw [Quartet.Closure.history,Quartet.Closure.history,List.append_assoc,q]
  by_cases r : i%15=14
  · rw [r,show (i+1)%15=0 by omega,show (i+1)/15=i/15+1 by omega,
      List.take_zero,List.append_nil,append_train,show train pulse [] 1=pulse by rw [train,train,List.append_nil]]
    rfl
  rw [show (i+1)/15=i/15 by omega,show (i+1)%15=i%15+1 by omega]

theorem traceAt (h : drop x n=Race.tail) (l : i≤t) :
    trace x (cut n t) i=Quartet.Closure.history i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Profile.join,trace,trace,arrival h (show i<t by omega),ih (by omega),successor]

theorem strip_step (k : Nat) (s : Tape) :
    Repeat.unscan pulse (strip k s)=strip k (Repeat.unscan pulse s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [strip,Guard.Stable.preserve Guard.Stable.base,ih,strip]

theorem strip_many (k j : Nat) (s : Tape) :
    Repeat.unscan (train pulse [] j) (strip k s)=strip k (Repeat.unscan (train pulse [] j) s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [train,Quartet.Phase.both,strip_step,ih,Quartet.Phase.both]

def loaded (k : Nat) (s : Tape) := strip k (Quartet.Closure.prepare (495*k) s)

theorem wraps (k : Nat) (s : Tape) :
    loaded (k+1) s=Restart.room false (loaded k s) := by
  have d (r : Nat) : Quartet.Closure.prepare (495*r) s=Repeat.unscan (train pulse [] (33*r)) s :=
    by rw [show 495*r=15*(33*r) by omega,Quartet.Closure.full]
  rw [loaded,loaded,Restart.room,strip_many,d,d,Nat.mul_succ,append_train,
    Quartet.Phase.both]
  rfl

theorem through (h : Restart.At x n (i,a) (loaded k s)) :
    Restart.At (steps x (495*k)) (n+713*k) (i+a.toNat*k,a) s := by
  induction k generalizing n i x with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact h
  | succ k ih =>
    have p := Restart.charge (i:=i) h.1 h.2.1 (h.2.2.trans (wraps k s))
    rw [show (false != a)=a by cases a <;> rfl] at p
    have q := ih (x:=steps x 495) (n:=n+713) (i:=i+a.toNat) ⟨by omega,p⟩
    rw [←steps_add,show 495+495*k=495*(k+1) by omega,show n+713+713*k=n+713*(k+1) by omega,
      show i+a.toNat+a.toNat*k=i+a.toNat*(k+1) by rw [Nat.mul_succ];omega] at q
    exact q

def openTape (x : Tape) (n t : Nat) (s : Tape) :=
  Rec.concat x (cut n t) (Quartet.Closure.prepare (t+495*size t) s)

theorem openStart (x : Tape) (n t : Nat) (s : Tape) :
    ∀j<cut n t,steps (openTape x n t s) t j=steps x t j :=
  agree (fun _ hj => if_pos hj) t

theorem openFinish (h : drop (steps x t) n=Race.tail) (s : Tape) :
    drop (steps (openTape x n t s) t) (cut n t)=Quartet.Closure.prepare (495*size t) s := by
  rw [Repeat.before,trits (openStart x n t s) t,traceAt h (Nat.le_refl t),openTape,Rec.tail,
    show 495*size t=15*(33*size t) by omega,Quartet.Closure.full,
    Quartet.Closure.prepare,Quartet.Closure.add,Quartet.Phase.both,Repeat.packed]

theorem connectAny (h : Restart.At (steps x t) n (i,a) Race.tail) (s : Tape) :
    Restart.At (steps (openTape x n t s) (t+495*size t)) (cut n t)
      (i+a.toNat*size t,a) s := by
  have r := openStart x n t s
  have p := keep (x:=steps (openTape x n t s) t) (n:=n)
    (fun j hj => r j (by unfold cut;omega)) h.2.1
  have q : ∀j<713*size t,drop (steps (openTape x n t s) t) n j=Race.tail j := by
    intro j hj
    exact (r (n+j) (by unfold cut;omega)).trans (congrFun h.2.2 j)
  have d := openFinish h.2.2 s
  rw [cut,Rec.split] at d
  rw [steps_add]
  exact through ⟨h.1,p,identify q d⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
