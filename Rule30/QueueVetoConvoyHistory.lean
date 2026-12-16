import Rule30.QueueVetoConvoyCommon

/-! The installer iterates one slot constructor. Every advancing
test starts exactly 96 commands after its predecessor. A uniform
odd slowdown preserves all the taps. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)

def socket : Copper.GuardFork.Socket := ⟨program,0,0,0⟩
def rate := socket.period
def stride := 13*rate
def stamp (b : Bool) (n : Nat) := elapsed program (input b n)
def tick (b : Bool) (n i : Nat) := stride*stamp b n i
def date (b : Bool) (n j : Nat) :=
  stride*(age (index n j) (template b n j)-age 0 (input b n))

theorem schedule (b : Bool) (n j : Nat) (l : j≤n+1) :
    date b n j=tick b n (index n j) := by rw [date,←template_eq _ _ _ l];rfl
theorem speed : 0<rate := socket.clock.positive

structure Board (b : Bool) (n : Nat) where
  c : Clock
  speed : c.P=rate
  ageZero : c.E=age 0 (input b n)
  top : c.d=0
  header : ∀i≥(0:Int),c.x i=socket.base i

def init (b : Bool) (n : Nat) : Board b n where
  c := {socket.clock with E:=age 0 (input b n)}
  speed := rfl
  ageZero := rfl
  top := rfl
  header _ _ := rfl

variable {b : Bool} {n : Nat}
namespace Board
variable (s : Board b n)

theorem table : Queue.Binary.Loaded s.c program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn,s.top,Int.zero_add,s.header _ (by omega),
    Copper.GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

def add (j : Nat) : Slot where
  c := s.c
  dyad k := by rw [s.speed];exact socket.dyad k
  i := index n j
  t := date b n j

def advance (j : Nat) : Board b n where
  c := (s.add j).clock
  speed := s.speed
  ageZero := s.ageZero
  top := s.top
  header r l := by
    have p := (s.add j).inside
    change _<s.c.d at p
    exact ((s.add j).above r (by rw [s.top] at p;omega)).trans (s.header r l)

def stretch : Clock where
  x := s.c.x
  d := s.c.d
  P := stride
  E := s.c.E
  B := s.c.distance
  H i l := by
    rw [stride,←s.speed,Nat.mul_comm]
    exact s.c.fixed _ _ l
  L k := by
    rw [stride,←s.speed,Nat.mul_assoc]
    exact (Copper.Fuse.oddChange (s.c.change k) (by decide : 13%2=1)).1

theorem stretched (k : Nat) : s.stretch.tap k=s.c.tap k := by
  apply (s.stretch.change k).unique
  rw [Clock.row,show s.stretch.P=13*rate from rfl,←s.speed,Nat.mul_assoc]
  exact Copper.Fuse.oddChange (s.c.change k) (by decide : 13%2=1)

end Board


def history (b : Bool) (n : Nat) : Nat → Board b n
  | 0 => init b n
  | j+1 => (history b n j).advance j

def trial (b : Bool) (n j : Nat) := (history b n j).add j
def last (b : Bool) (n : Nat) := trial b n (n+1)
def ready (b : Bool) (n : Nat) := history b n (n+2)
def clock (b : Bool) (n : Nat) := (ready b n).stretch

theorem earlier (b : Bool) (n j k : Nat) (l : j<k) :
    Saved (history b n k).c (trial b n j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact (trial b n j).saved
    apply (ih u).retain (trial b n k) rfl
    · change 5≤index n j;unfold index batchAt second;omega
    change index n j+96≤index n k
    unfold index batchAt;omega

theorem preserved (b : Bool) (n j : Nat) (l : j≤n+1) :
    Saved (ready b n).c (trial b n j) := earlier b n j (n+2) (by omega)

theorem sizes (b : Bool) (n : Nat) : (input b n).length=48*(width n+2) := by
  have h (k : Nat) : (copies nextA k).length=12*k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [copies,List.length_append,ih];have : nextA.length=12 := rfl;omega
  rw [input,Siren.size,source,List.length_append,List.length_append,h]
  have : (prelude b).length=12 := rfl
  have : nextZ.length=12 := rfl
  omega

theorem roomy (b : Bool) (n j : Nat) : age 0 (input b n)≤2^index n j := by
  have d := (Queue.Binary.bounds (input b n)).2
  have g : 2^((input b n).length+1+2)≤2^index n j :=
    Nat.pow_le_pow_right (by decide) (by rw [sizes];unfold index batchAt second;omega)
  rw [Nat.pow_add _ _ 2,show 2^2=4 by decide] at g
  rw [age,Nat.pow_zero,Nat.one_mul];omega

theorem aligned (b : Bool) (n j : Nat) (l : j≤n+1) :
    Aligned (clock b n) (trial b n j) := by
  have e := preserved b n j l
  refine ⟨?_,(ready b n).ageZero.trans (history b n j).ageZero.symm,
    ?_,e.kept,?_⟩
  · change 13*rate=13*(history b n j).c.P
    rw [(history b n j).speed]
  · change (ready b n).c.E≤2^index n j
    rw [(ready b n).ageZero];exact roomy ..
  rw [clock,(ready b n).stretched,(ready b n).stretched,(ready b n).stretched]
  exact e.taps

theorem measured (b : Bool) (n j : Nat) (l : j≤n+1) :
    (trial b n j).a=(!b) ∧ (trial b n j).b=control b n j := by
  obtain ⟨u,e⟩ := senses b n j l
  apply (aligned b n j l).read _ _ u
  change date b n j=stride*(age (index n j) _-(ready b n).c.E)
  rw [date,e,(ready b n).ageZero]

end Rule30.QueueVeto.Convoy
