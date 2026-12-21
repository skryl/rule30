import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedSync
import Rule30.GridRevisitClockRailCounterRestartScript

/-!
The synchronization interval also computes. Each 713-ray block
increments an unbounded pulse count exactly when the incoming
marker is high. The same marker survives to the new program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
open RingScan Carry Shadow.Control Counter Growth Race
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 4000

variable {x y s : Tape} {n i t k : Nat} {a : Bool}

def strip : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => Rec.concat minusBits.testBit 713 (strip k s)

theorem steady (e : Repeat.unscan pulse s=s) (k : Nat) :
    Repeat.unscan pulse (strip k s)=strip k s := by
  induction k with
  | zero => exact e
  | succ k ih => rw [strip,Guard.Stable.preserve Guard.Stable.base,ih]

theorem wrap (e : Repeat.unscan pulse s=s) (k : Nat) :
    strip (k+1) s=Restart.room false (strip k s) := by
  rw [Restart.room,Guard.Stable.repeatable (steady e k)]
  rfl

theorem identify (h : ∀j<713*k,x j=Race.tail j) (d : drop x (713*k)=s) :
    x=strip k s := by
  induction k generalizing x with
  | zero =>
    rw [Nat.mul_zero,Hidden.zero] at d
    exact d
  | succ k ih =>
    have h' : ∀j<713*k,drop x 713 j=Race.tail j := by
      intro j hj
      have b : drop Race.tail 713=Race.tail := Restart.Sync.cyclic 0
      exact (h (713+j) (by omega)).trans (congrFun b j)
    rw [show 713*(k+1)=713+713*k by omega,Rec.split] at d
    have r := ih h' d
    funext j
    rw [strip,Rec.concat]
    split
    · rw [h j (by omega)]
      change (minusBits.testBit (j%713))=_
      rw [Nat.mod_eq_of_lt (by assumption)]
    rw [←r,drop,show 713+(j-713)=j by omega]

theorem drive (h : Restart.At x n (i,a) (strip k s)) (e : Repeat.unscan pulse s=s) :
    Restart.At (steps x (495*k)) (n+713*k) (i+a.toNat*k,a) s := by
  induction k generalizing n i x with
  | zero => simpa [steps,strip]
  | succ k ih =>
    have d := h.2.2.trans (wrap e k)
    have p := Restart.charge (i:=i) h.1 h.2.1 d
    rw [show (false != a)=a by cases a <;> rfl] at p
    have q := ih (x:=steps x 495) (n:=n+713) (i:=i+a.toNat) ⟨by omega,p⟩
    rw [←steps_add,show 495+495*k=495*(k+1) by omega,show n+713+713*k=n+713*(k+1) by omega,
      show i+a.toNat+a.toNat*k=i+a.toNat*(k+1) by rw [Nat.mul_succ];omega] at q
    exact q

theorem connect (h : Restart.At (steps x t) n (i,a) Race.tail)
    (e : Repeat.unscan pulse s=s) :
    Restart.At (steps (splice x n t s) (t+495*size t)) (cut n t)
      (i+a.toNat*size t,a) s := by
  have r := start x n t s
  have p := keep (x:=steps (splice x n t s) t) (n:=n)
    (fun j hj => r j (by unfold cut;omega)) h.2.1
  have q : ∀j<713*size t,drop (steps (splice x n t s) t) n j=Race.tail j := by
    intro j hj
    exact (r (n+j) (by unfold cut;omega)).trans (congrFun h.2.2 j)
  have d := finish h.2.2 e
  rw [cut,Rec.split] at d
  rw [steps_add]
  exact drive ⟨h.1,p,identify q d⟩ e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Buffer
