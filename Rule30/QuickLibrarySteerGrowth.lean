import Rule30.QuickLibrarySteerMonitor
import Rule30.CompassArchive

/-!
The growing word admits an external decoder. Each completed live pass
adds ten sites. A class of initial words provably runs without end.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor
open Packet Plan.Packed
open Watched (Top)
open Rotor.Front.Pair.Compass.Port.Wake.Archive (restore restore_eq top_run)

variable {x : Row} {j : Int} {n w : Nat}

private theorem same (a t : Nat) : evolve a t=Rotor.Front.evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [evolve,ih,Rotor.Front.evolve];rfl

private theorem high (w i : Nat) :
    (join 1 10 0x2a9 w).testBit (10+i)=w.testBit i := by
  simpa [Plan.Packed.bit,show 10+i-10=i by omega] using
    (join_right (L:=1) (x:=0x2a9) (y:=w) (i:=10+i) (n:=10) (j:=0) (by omega))

theorem growth (h : Top w n) : Top (advance w) (n+10) := by
  rw [advance,same]
  apply top_run
  constructor
  · rw [Nat.add_comm,high,h.1]
  intro i hi
  rw [show i=10+(i-10) by omega,high,h.2 _ (by omega)]

theorem grows (h : Top w n) (k : Nat) : Top (word w k) (n+10*k) := by
  induction k generalizing n w with
  | zero => exact h
  | succ k ih =>
    rw [show n+10*(k+1)=n+10+10*k by omega]
    exact ih (growth h)

theorem Ready.edge (h : Ready x j w) (far : 19≤j)
    (last : Top w n) {k : Nat} (l : live w k) :
    let p := run x (11*k)
    let i := j+↑k+30
    p (i+↑(n+10*k))=true ∧ ∀ m>n+10*k, p (i+↑m)=false := by
  have data := (h.passes far l).1.data
  have edge := Motor.grows last k
  exact ⟨(data _).trans edge.1,fun m le => (data _).trans (edge.2 _ le)⟩

/-- This inverse runs outside Rule 30. -/
def undo (w : Nat) := restore 11 w >>> 10

theorem undo_advance (w : Nat) : undo (advance w)=w := by
  rw [undo,advance,same,restore_eq]
  exact Nat.eq_of_testBit_eq fun i => (Nat.testBit_shiftRight ..).trans (high _ _)

def rewind : Nat → Nat → Nat
  | 0,w => w
  | k+1,w => undo (rewind k w)

theorem recover (w k : Nat) : rewind k (word w k)=w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [rewind,show word w (k+1)=word (advance w) k by rfl,ih,undo_advance]

theorem faithful {u v : Nat} (k : Nat) (eq : word u k=word v k) : u=v :=
  (recover _ _).symm.trans ((congrArg (rewind k) eq).trans (recover _ _))

/-- A fixed, two-bit prefix keeps the moving head pointed east. -/
theorem Ready.east (h : Ready x j w) (prefixEq : w%4=2) : Present x j true := by
  have two : Has x (j+↑(30:Nat)) 2 2 := by
    intro i hi
    rw [show j+↑(30:Nat)=j+30 by omega,h.data,←prefixEq,show (4:Nat)=2^2 by rfl,
        Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact ⟨h.head.rail,h.head.word.append two⟩

theorem escape (prefixEq : w%4=2) : ¬ Halts advance done w := by
  have ready := prepared 19 w
  intro event
  obtain ⟨t,hit⟩ := (correct ready (by decide)).mp event
  have east := (ready.east prefixEq).repeat (t/11)
  simp only [dur,move,↓reduceIte,Int.one_mul] at east
  rw [show t=11*(t/11)+t%11 by omega,run_add] at hit
  apply hit
  rw [east.shield _ _ (by omega),east.shield _ _ (by omega),←run_wall]
  exact match_wall _ _

theorem empty_runs : ¬ Halts advance done 0 := by
  rintro ⟨n,event⟩
  cases n with
  | zero => exact (show ¬done 0 by unfold done; decide) event
  | succ n => exact escape (w:=advance 0) (by decide) ⟨n,event⟩

end Rule30.Quick.Seven.Library.Steer.Motor
