import Rule30.TrackSpoolEdgeFixed

/-! Exact reduction to the first cold count outside the uniform
halting theorem. Equalities here concern the actual eight-rule
cyclic tag program. They give a source-side compiler, without
postulating an alarm or a simulator for unrestricted inputs. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def target (p : Bool) (w : Word) : Window.Config := Weave.start table (p,w)
def clock (d : Nat) (p : Bool) (v : Word) :=
  Weave.clock table (true,Depth.word d 0 (fixed d p v)) (3*d+8)
def depth (n : Nat) := n.log2/2+2

variable {d : Nat} {v : Word}

theorem fits (n : Nat) : Fits (depth n) n := by
  have l := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n))
    (Nat.pow_le_pow_right (show 0<2 by decide)
      (show n.log2+1≤2*depth n-2 by unfold depth;omega))
  refine ⟨by unfold depth;omega,?_⟩
  unfold finalOffset quarter
  rw [show 2*depth n-1=2*depth n-2+1 by unfold depth;omega,Nat.pow_succ];omega

theorem steps (p : Bool) (h : Fits d v.length) (t : Nat) :
    iterateSource CTS.next (Depth.source d (fixed d p v)) (clock d p v+t)=
      iterateSource CTS.next (target p (false::v)) t := by
  rw [Code.plus]
  have g := machine.reached (true,Depth.word d 0 (fixed d p v)) (3*d+8)
  rw [load p h] at g
  exact congrArg (fun c => iterateSource CTS.next c t) g

theorem epochs (p : Bool) (h : Fits d v.length) (k : Nat) :
    Code.epoch (Depth.source d (fixed d p v)) (2*(3*d+8)+k)=
      Code.epoch (target p (false::v)) k := by
  induction k with
  | zero =>
    change Code.epoch (Weave.start machine.compile _) (2*(3*d+8))=_
    rw [Weave.at_round,Weave.Machine.simulated,load p h];rfl
  | succ k ih => rw [Nat.add_succ,Code.epoch,ih,Code.epoch]

theorem same (p : Bool) (h : Fits d v.length) :
    Halts CTS.next CTS.halted (Depth.source d (fixed d p v)) ↔
      Halts CTS.next CTS.halted (target p (false::v)) := by
  change Weave.Stops machine.compile (true,Depth.word d 0 (fixed d p v)) ↔ _
  rw [Track.shifted machine _ (3*d+8),load p h]
  rfl

/-- Leading symbols survive a low-phase thinning but are dropped
at the next high phase. Their values cannot affect that date. -/
theorem sync (p b : Bool) (v : Word) :
    ∃k,machine.state (p,b::v) k=machine.state (p,false::v) k := by
  suffices g : ∀ n (v : Word),v.length=n → ∀p,
      ∃k,machine.state (p,b::v) k=machine.state (p,false::v) k from g _ v rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w e q
    cases q
    · cases w with
      | nil => exact ⟨2,by cases b <;> rfl⟩
      | cons a w =>
        have l : (Track.thin w).length<n := by
          rw [Track.thin_length];rw [List.length_cons] at e;omega
        obtain ⟨k,h⟩ := ih _ l _ rfl (decide ((w.length+1+1)%2=1))
        refine ⟨1+k,?_⟩
        rw [Weave.Machine.advance,Weave.Machine.advance]
        have u (x : Bool) :
            machine.state (false,x::a::w) 1=(decide ((w.length+1+1)%2=1),x::Track.thin w) := by
          change (Track.machine payload).turn (false,x::a::w)=_
          rw [Track.halve,Track.thin,List.length_cons,List.length_cons]
        rw [u,u,h]
    refine ⟨1,?_⟩
    change (Track.machine payload).turn (true,b::w)=(Track.machine payload).turn (true,false::w)
    rw [Track.substitute,Track.substitute,List.length_cons,List.length_cons];rfl

theorem halts (p b : Bool) (h : Fits d v.length) :
    Halts CTS.next CTS.halted (Depth.source d (fixed d p v)) ↔
      Halts CTS.next CTS.halted (target p (b::v)) := by
  rw [same p h]
  obtain ⟨k,e⟩ := sync p b v
  change Weave.Stops machine.compile (p,false::v) ↔ Weave.Stops machine.compile (p,b::v)
  rw [Track.shifted machine _ k,Track.shifted machine (p,b::v) k,e]

/-- The uniform count bound is attained for every positive d.
One extra cold can already give the perpetually growing pair. -/
theorem sharp (a : 0<d) :
    ∃bs : Word,bs.count false=2^(2*d)+1 ∧ ¬Halts CTS.next CTS.halted (Depth.source d bs) := by
  have t : 2*([true] : Word).count true≤quarter d :=
    Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤2*d-1 by omega)
  refine ⟨encode d (instructions true [true]),edge a (by rw [number];exact t),?_⟩
  change ¬Weave.Stops machine.compile (true,Depth.word d 0 _)
  rw [Track.shifted machine _ (3*d+8),recover a true _ t]
  exact TrackSpool.alive

end Rule30.TrackSpool.Edge
