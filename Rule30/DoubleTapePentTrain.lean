import Rule30.DoubleTapePentTrack
import Rule30.DoubleTapePentPeriod

/-!
A train of arbitrarily wide fresh registers. At each boundary
the computed five-state result itself requests the number of
debits on the next input. No bank contains a branch decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
open Two.Feedback
set_option Elab.async false

structure Train where
  bank : Nat → Bank

namespace Train

def offset (u : Train) : Nat → Nat
  | 0 => 0
  | h+1 => u.offset h+(u.bank h).n

def cursor (u : Train) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let (h,j) := u.cursor i
    if j+1<(u.bank h).n then (h,j+1) else (h+1,0)

def script (u : Train) : Stream := fun i =>
  let (h,j) := u.cursor i
  (u.bank h).script j

def input (u : Train) (q : State) := Stream.input u.script q
def date (u : Train) (h : Nat) := 8756*u.offset h
def phase (u : Train) (q : State) : Nat → State
  | 0 => q
  | h+1 => Limb.failed (u.phase q h) (u.bank h).amount

variable {u : Train} {h i j n : Nat} {q : State} {x : Row}

theorem grows (u : Train) (h : Nat) : u.offset h<u.offset (h+1) := by
  rw [offset,Bank.n]
  omega

theorem advance (a : u.cursor (u.offset h)=(h,0)) (lt : j<(u.bank h).n) :
    u.cursor (u.offset h+j)=(h,j) := by
  induction j with
  | zero => exact a
  | succ j ih =>
    rw [←Nat.add_assoc,cursor,ih (by omega)]
    exact if_pos lt

theorem begin_bank (u : Train) (h : Nat) : u.cursor (u.offset h)=(h,0) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [offset,Bank.n,←Nat.add_assoc,cursor,advance ih (by unfold Bank.n;omega)]
    exact if_neg (Nat.lt_irrefl _)

theorem segment (u : Train) (h : Nat) : Segment u.script (u.offset h) (u.bank h) := by
  intro j lt
  rw [script,advance (u.begin_bank h) lt]

theorem cover (u : Train) (i : Nat) : ∃ h j, j<(u.bank h).n ∧ i=u.offset h+j := by
  induction i with
  | zero => exact ⟨0,0,by unfold Bank.n;omega,rfl⟩
  | succ i ih =>
    obtain ⟨h,j,lt,e⟩ := ih
    by_cases b : j+1<(u.bank h).n
    · exact ⟨h,j+1,b,by omega⟩
    exact ⟨h+1,0,by unfold Bank.n;omega,by rw [offset];omega⟩

theorem duration (u : Train) (i : Nat) : (u.script i).period=8756 := by
  obtain ⟨h,j,lt,rfl⟩ := u.cover i
  rw [u.segment h j lt,Bank.duration]

theorem clock (u : Train) (i : Nat) : Stream.clock u.script i=8756*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,u.duration,Nat.mul_succ]

theorem next (u : Train) (h : Nat) : u.date (h+1)=u.date h+(u.bank h).time := by
  rw [date,offset,Nat.mul_add]
  rfl

theorem control (u : Train) (q : State) (h : Nat) :
    Stream.state u.script q (u.offset h)=u.phase q h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [offset,(u.segment h).phase q (Nat.le_refl _),ih,phase]
    exact (u.bank h).completed _

theorem block (r : Track u.script q x n) (le : u.offset (h+1)≤n) :
    let y := run x (u.date h)
    let a := u.phase q h
    Pent.read y=a ∧ (u.bank h).trace y a (u.bank h).n ∧
      Pent.read (run x (u.date (h+1)))=u.phase q (h+1) := by
  have g := r.mode (u.offset h) (Nat.le_trans (Nat.le_of_lt (u.grows h)) le)
  have e := (r.measured (u.segment h) le).1
  have v := r.mode (u.offset (h+1)) le
  rw [u.clock,u.control] at e g v
  exact ⟨g.readout,e,v.readout⟩

theorem executes (u : Train) (q : State) (h : Nat) :
    let y := run (u.input q) (u.date h)
    let a := Pent.read y
    let v := u.bank h
    v.trace y a v.n ∧ v.word y Five.Fourth.source=v.bits ∧
    (value (v.word y (Limb.write 3))+a.val)%v.modulus=v.amount ∧
    Pent.read (run (u.input q) (u.date (h+1)))=Limb.failed a v.amount := by
  obtain ⟨r,e,g⟩ := u.block (Track.infinite u.script q (u.offset (h+1))) (Nat.le_refl _)
  dsimp only [input]
  rw [r,g,phase]
  exact ⟨e,(Bank.written e).1,Bank.charged e,rfl⟩

theorem pin (u : Train) (j : Int) : u.input 0 j≠u.input 4 j ↔ j= -2 := Stream.single _ _

theorem periodic (k : Nat) (pos : 0<k) (repeatBank : ∀ i, u.bank (i+k)=u.bank i) :
    Stream.Repeats u.script 0 (u.offset k) := by
  have e (i : Nat) : u.offset (i+k)=u.offset i+u.offset k := by
    induction i with
    | zero => rw [Nat.zero_add,offset,Nat.zero_add]
    | succ i ih =>
      rw [show i+1+k=i+k+1 by omega,offset,ih,repeatBank,offset]
      omega
  refine ⟨?_,?_⟩
  · cases k with
    | zero => omega
    | succ k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (u.grows k)
  intro i _
  obtain ⟨a,j,lt,rfl⟩ := u.cover i
  rw [show u.offset a+j+u.offset k=u.offset (a+k)+j by rw [e];omega,
    u.segment (a+k) _ (by rw [repeatBank];exact lt),u.segment a _ lt,repeatBank]

theorem compiled (k : Nat) (pos : 0<k) (repeatBank : ∀ i, u.bank (i+k)=u.bank i)
    (initial : List Bool → State) (w : List Bool) :
    (Stream.compile u.script 0 (u.offset k) initial).row w=u.input (initial w) :=
  (periodic k pos repeatBank).built _ _

end Train
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
