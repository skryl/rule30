import Rule30.GridRevisitClockRailCounterRestartSync
import Rule30.BobbinRelayRailTwinQuartetStream

/-!
Replacing the far end of a MINUS supply by a different clocked tape.
After t ticks the new tape appears in phase zero, exactly as if it
had been installed then. It is installed once, at time zero. The
length of the buffer is independent of the operand values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
open RingScan Carry Shadow.Control Counter Growth Race
open Grid.Revisit.ClockRail.Machine.Restart
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 4500

def size (t : Nat) := (t+119)/120+1
def cut (n t : Nat) := n+713*size t

variable {x y s : Tape} {n m i t : Nat}

theorem reach (h : drop x n=Race.tail) (i : Nat) :
    drop (passes x i) (n+713*((i+119)/120))=Lock.phase i := by
  have a := Sync.initial h (i/120)
  by_cases u : i%120=0
  · rw [show 120*(i/120)=i by omega,show (i/120)=(i+119)/120 by omega] at a
    rw [Lock.phase,Lock.bits,show i%15=0 by omega,if_pos rfl]
    exact a
  have b := Sync.inside a (i%120) (by omega)
  rw [←passes_add,show 120*(i/120)+i%120=i by omega,Nat.add_assoc,
    show 713*(i/120)+713=713*((i+119)/120) by omega] at b
  rw [b,Lock.phase,Lock.phase,Lock.bits,Lock.bits,show i%120%15=i%15 by omega]

theorem clock (h : drop x n=Lock.phase i) (k : Nat) :
    state x (n+713*k+713)=Lock.key i := by
  have a : Lock.phase (i%15)=Lock.phase i := by simp [Lock.phase,Lock.bits]
  have d := Lock.block (h.trans a.symm) k
  rw [along]
  exact (sameCarry (x:=drop x (n+713*k)) (y:=(Lock.bits (i%15)).testBit) d _).trans
    ((Lock.sync ⟨i%15,by omega⟩ _).trans (by simp [Lock.key]))

theorem arrival (h : drop x n=Race.tail) (l : i<t) :
    state (passes x i) (cut n t)=Lock.key i := by
  have e := clock (reach h i) ((t+119)/120-(i+119)/120)
  rw [show n+713*((i+119)/120)+713*((t+119)/120-(i+119)/120)+713=cut n t by
    unfold cut size;omega] at e
  exact e

theorem advance (e : Repeat.unscan pulse s=s) (i : Nat) :
    Repeat.unscan (pulse.take (i%15) ++ [Lock.key i]) s =
    Repeat.unscan (pulse.take ((i+1)%15)) s := by
  have p : ∀j : Fin 15,pulse.take j.val ++ [Lock.key j.val]=pulse.take (j.val+1) := by
    decide +kernel
  have q := p ⟨i%15,by omega⟩
  change pulse.take (i%15) ++ [Lock.key (i%15)]=pulse.take (i%15+1) at q
  rw [show Lock.key (i%15)=Lock.key i by simp [Lock.key]] at q
  rw [q]
  by_cases r : i%15=14
  · rw [r,show (i+1)%15=0 by omega]
    exact e
  rw [show i%15+1=(i+1)%15 by omega]

theorem transport (h : drop x n=Race.tail) (e : Repeat.unscan pulse s=s) (l : i≤t) :
    Repeat.unscan (trace x (cut n t) i) s=Repeat.unscan (pulse.take (i%15)) s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Profile.join,trace,trace,arrival h (show i<t by omega),
      Quartet.Phase.both,ih (by omega),←Quartet.Phase.both,advance e]

theorem agree (h : ∀j<n,x j=y j) (t : Nat) : ∀j<n,steps x t j=steps y t j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j hj
    rw [steps,steps]
    match j with
    | 0 => exact ih _ hj
    | 1 => rw [push,push,ih _ hj,ih _ (by omega)]
    | j+2 => rw [push,push,ih _ hj,ih _ (by omega),ih _ (by omega)]

theorem trits (h : ∀j<n,x j=y j) (t : Nat) : trace x n t=trace y n t :=
  (Profile.launch h t).trans (Profile.launch (x:=y) (n:=n) (fun _ _ => rfl) t).symm

theorem keep {p a : Trace} {d : Nat} (h : ∀j<n,x j=y j) (e : Primed y n p d a) :
    Primed x n p d a :=
  ⟨e.length,(trits h _).trans e.incoming,(trits (agree h d) _).trans e.train,
    (trits (agree (agree h d) a.length) _).trans e.mark⟩

def splice (x : Tape) (n t : Nat) (s : Tape) :=
  Rec.concat x (cut n t) (Repeat.unscan (pulse.take (t%15)) s)

theorem start (x : Tape) (n t : Nat) (s : Tape) :
    ∀j<cut n t,steps (splice x n t s) t j=steps x t j :=
  agree (fun _ hj => if_pos hj) t

theorem finish (h : drop (steps x t) n=Race.tail) (e : Repeat.unscan pulse s=s) :
    drop (steps (splice x n t s) t) (cut n t)=s := by
  rw [Repeat.before,trits (start x n t s) t,splice,Rec.tail,
    ←transport h e (Nat.le_refl t),Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
