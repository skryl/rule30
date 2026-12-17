import Rule30.TrackQuorumCheckpointRaw

/-! The checkpoint argument on the two exact universal compilers.
The padding starts each program at entry zero and above any prescribed
lower bound on X. Unmodified starts and unmodified raw samples are used. -/
namespace Rule30.TrackQuorum.Checkpoint
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def fixed (z : Input) := Track.Fixed.encoding.row
  (Track.Fixed.input (Two.CM.program z.1) (Two.CM.start z.1 z.2))

def twin (z : Input) := Track.Twin.Fixed.row (Two.CM.program z.1) (Two.CM.start z.1 z.2)

def normalized (x : Installation) (L : Nat) : Installation := fun z => x (pad z L 1)

theorem entry (z : Input) (L : Nat) :
    (pad z L 1).2.pc=0 ∧ (pad z L 1).2.x=z.2.x+(L+1) ∧ L<(pad z L 1).2.x :=
  ⟨rfl,index ..,by rw [index];omega⟩

variable {α : Type} {M : Reader α} {x : Installation} {clock : Nat → Nat}
variable {L n : Nat}

def Solves (M : Reader α) (x : Installation) :=
  ∀z,z.2.pc=0 → ((∃i,(trace M x).report z i=true) ↔ stops z)

theorem change (M : Reader α) (x : Installation) (L : Nat) (z : Input) (t : Nat) :
    state M (normalized x L) z t=state M x (pad z L 1) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,state,ih];rfl

theorem isolated (h : Solves M x) (L : Nat) : Correct (trace M (normalized x L)) := by
  intro z
  have e (i : Nat) : (trace M (normalized x L)).report z i=(trace M x).report (pad z L 1) i := by
    rw [trace,trace];dsimp only
    rw [change];rfl
  exact (exists_congr fun i => Iff.of_eq (congrArg (·=true) (e i))).trans
    ((h _ (entry z L).1).trans (padded z L 1))

theorem finite (A : Trace (Fin n)) (clock : Nat → Nat) : Bound A clock n :=
  fun _ => ⟨List.ofFn (fun j : Fin n => j),Nat.le_of_eq List.length_ofFn,
    fun _ _ => List.mem_ofFn.mpr ⟨_,rfl⟩⟩

def Quiet (M : Reader α) (x : Installation) :=
  ∀a,live a → ∃N,∀t,N≤t →
    M.respond t (state M x a t) false=M.respond t (state M x a t) true

theorem awake (h : Quiet M x) (a : Input) : ¬Fresh M x a := by
  intro f
  obtain ⟨N,d⟩ := h a f.1
  obtain ⟨_,t,_,_,l,w⟩ := f.2 N
  exact w.2.2.2 (d t l)

def Outcome (M : Reader (Fin n)) (x : Installation) (L : Nat) (clock : Nat → Nat) :=
  let y := normalized x L
  Decision (trace M y) clock n ∨ ∃a,Crowd (trace M y) clock a ∧ Fresh M y a

theorem bounded (M : Reader (Fin n)) (h : Solves M x) (L : Nat) (d : Late clock) :
    Outcome M x L clock :=
  physical (isolated h L) d (finite _ _)

theorem fixedRule (M : Reader (Fin n)) (h : Solves M fixed) (L : Nat) (d : Late clock) :
    Outcome M fixed L clock := bounded M h L d

theorem twinRule (M : Reader (Fin n)) (h : Solves M twin) (L : Nat) (d : Late clock) :
    Outcome M twin L clock := bounded M h L d

theorem forcedDecision (M : Reader (Fin n)) (h : Solves M x) (L : Nat)
    (q : Quiet M (normalized x L)) :
    Decision (trace M (normalized x L)) id n := by
  rcases bounded M h L (clock:=id) (fun i => ⟨i,fun _ a => a⟩) with c|⟨a,_,w⟩
  · exact c
  exact False.elim (awake q a w)

end Rule30.TrackQuorum.Checkpoint
