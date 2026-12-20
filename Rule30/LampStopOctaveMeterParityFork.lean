import Rule30.LampStopOctaveMeterParityLive
import Rule30.GridRevisitPhaseFork

/-!
The first requested record now supplies an arithmetic digit as well as
an address. A real low/high distinction reaches the next command, with
equalized arrival time for the two payloads at a given address. One
neutral leading command places the full register inside the receiver.
-/
namespace Rule30.LampStop.Octave.Meter.Parity.Fork
open HiddenFollow.Pair (Bits replace)
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open HiddenTile.Restart (Past)
open Grid.Revisit.PhaseCounter.Delay.Latch (First)
open Stream (Event Active)

abbrev Port := Grid.Revisit.PhaseCounter.Fork.launch

def cap (N : Nat) := 3*(N-1)
def index (N k : Nat) := 3*(N-1-k)
def initial (N k : Nat) (b : Bool) := pack (index N k) b
def idle : Event := .work ⟨.hold,false⟩
def code (u : List Event) := idle::u
def place (N : Nat) (u : List Event) := Stream.port 11826 (cap N) (code u)
def bank (N : Nat) (q w : Bits) (u : List Event) :=
  Port (place N u) (Stream.plate 11826 (cap N) (code u)) q w

variable {N k : Nat} {q w : Bits}

theorem size (u : List Event) : 11826≤4400+10489*(code u).length := by
  rw [code,List.length_cons]
  omega

theorem neutral (z : Int) (u : List Event) : eval z (code u)=eval z u := by
  have s : step idle z=z := by
    simp [step,read,idle,Event.job,Job.amount,Unary.Op.apply]
  rw [show eval z (code u)=eval (step idle z) u by rfl,s]

theorem installed (N : Nat) (q w : Bits) (u : List Event) :
    Stream.Installed (bank N q w u) 11826 (cap N) (code u) :=
  Stream.installed (Grid.Revisit.PhaseCounter.Fork.west _ _ _ _) (Stream.enough (size u))

theorem selected (w : Bits) (u : List Event) (a : First q k) (l : k<N) :
    Active (bank N q w u) 11826 (cap N) (index N k) (w k) (code u) := by
  refine ⟨installed _ _ _ _,by unfold index cap;omega,_,_,
    Grid.Revisit.PhaseCounter.Fork.active _ _ w a,?_,?_⟩
  · unfold Stream.base index cap
    cases h : w k
    · rw [if_neg (by decide),if_neg (by decide),show Tally.mark .high=488 by rfl];omega
    rw [if_pos rfl,if_pos rfl,show Tally.mark .low=500 by rfl];omega
  cases w k <;> rfl

theorem absent (N : Nat) (w : Bits) (u : List Event) (a : ∀i,q i=false) (t : Nat) :
    ¬detector.fires (run (bank N q w u) t) :=
  (installed _ _ _ _).quiet (Grid.Revisit.PhaseCounter.Fork.absent _ _ _ a) t

theorem exterior (h : finite N q w) (u : List Event) :
    Past (bank N q w u) (-519-4*↑(Stream.cutoff 11826 (cap N) (code u))) ∧
    ∀r,Grid.Revisit.PhaseCounter.Fork.home (place N u) (N+1)≤r →
      bank N q w u r=(Grid.Revisit.PhaseCounter.Fork.record false).testBit
        ((r-(place N u+3159)).toNat%12226) :=
  ⟨(installed _ _ _ _).exterior,Grid.Revisit.PhaseCounter.Fork.east _ _ _ _ _ h⟩

theorem live (w : Bits) (u : List Event) (a : First q k) (l : k<N) :
    detector.eventually (bank N q w u) ↔ 0<eval (initial N k (w k)) u := by
  rw [result (selected w u a l),neutral]
  rfl

theorem alarm (h : finite N q w) (u : List Event) :
    detector.eventually (bank N q w u) ↔
      ∃k,k<N ∧ First q k ∧ 0<eval (initial N k (w k)) u := by
  constructor
  · intro hit
    rcases pick q N with ⟨k,l,a⟩ | a
    · exact ⟨k,l,a,(live w u a l).mp hit⟩
    have z (k : Nat) : q k=false := by
      by_cases b : k<N
      · exact a _ b
      exact (h k (by omega)).1
    exact False.elim (absent N w u z _ hit.choose_spec)
  rintro ⟨k,l,a,g⟩
  exact (live w u a l).mpr g

theorem request (N : Nat) (q w : Bits) (u : List Event) (k : Nat) :
    let j := place N u
    let x := bank N q w u
    let i := Grid.Revisit.PhaseCounter.Fork.query j k
    x i=(!q k) ∧ x (Grid.Revisit.PhaseCounter.Fork.data j k)=(!w k) ∧
      ∀b,put x i (!b)=bank N (replace q k b) w u := by
  have y := (Grid.Revisit.PhaseCounter.Fork.loaded (place N u)
    (Stream.plate 11826 (cap N) (code u)) q w).raw k
  exact ⟨y.1,y.2,Grid.Revisit.PhaseCounter.Fork.request _ _ _ _ _⟩

theorem walk_alarm (w : Bits) (a : First q k) (l : k<N) (n : Nat) :
    detector.eventually (bank N q w (up n)) ↔
      0<(if w k then (↑(index N k):Int)-↑n else ↑(index N k)+↑n) := by
  rw [live w _ a l,initial,(walk _ _ n).1,positive]

theorem discriminate (w : Bits) (a : First q k) (l : k<N) :
    detector.eventually (bank N q w (up (cap N+1))) ↔ w k=false := by
  rw [walk_alarm w a l]
  unfold cap index
  cases w k <;> simp <;> omega

end Rule30.LampStop.Octave.Meter.Parity.Fork
