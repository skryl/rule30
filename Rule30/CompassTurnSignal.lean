import Rule30.CompassTurnClock

/-!
A physical decision at arbitrary address j. Test the same ray
twice before a candidate return. The first candidate is rejected
precisely if this bit has changed. A second rejection is impossible.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Tally (Board)
open HeadContact (Train)
open Ruler (frame add)

abbrev Panel := Gray.Panel

namespace Panel
variable (q : Panel)

def stream (t : Nat) : Row := frame (q.e.phase (2^q.i*t)) (q.age q.cap)
def tag (j : Nat) := q.tap (j+3)
def sequence (j k : Nat) := q.stream (base j+unit j*k) (q.tag j)
def slots (j : Nat) := oriented (q.sequence j)
def before (n j p : Nat) := date n j p (q.slots j).1
def after (n j p : Nat) := date n j p (q.slots j).2
def signal (n j p : Nat) :=
  q.stream (q.before n j p) (q.tag j) ^^ q.stream (q.after n j p) (q.tag j)

theorem continuous {a b : Nat} (h : a≤b) :
    frame (q.stream a) (q.P*(b-a))=q.stream b := by
  rw [stream,stream,Train.phase,Train.phase,←add,←add,←add]
  unfold Board.P Train.spacing
  rw [←Nat.mul_assoc,←Nat.mul_assoc,show q.e.period*2^q.i*(b-a)=
      q.e.period*2^q.i*b-q.e.period*2^q.i*a by rw [Nat.mul_sub]]
  have u := Nat.mul_le_mul_left (q.e.period*2^q.i) h
  apply congrArg (frame q.e.seed)
  omega

theorem cell (t j : Nat) :
    Rightmost (q.stream (t+2^j)) (q.stream t) (q.tap j) := by
  rw [stream,stream,Nat.mul_add,←Nat.pow_add,Nat.add_comm,q.e.phase_add,Train.phase]
  apply Ruler.front
  apply Ruler.front
  have h := q.e.armed (q.i+j) 1
  rw [Nat.mul_one] at h
  refine ⟨?_,h⟩
  change q.e.phase (2^(q.i+j)) (q.e.ray (q.i+j))≠q.e.seed (q.e.ray (q.i+j))
  rw [←Nat.zero_add (2^(q.i+j)),q.e.carry,q.e.zero];simp

theorem antiperiod (j k : Nat) : q.sequence j (k+4)=(!q.sequence j k) := by
  have g := (q.cell (base j+unit j*k) (j+3)).1
  rw [sequence,sequence,tag,Nat.mul_add,←Nat.add_assoc,show unit j*4=2^(j+3)
      by exact (Nat.pow_add 2 (j+1) 2).symm]
  exact Bool.eq_not_of_ne g

theorem timely {n j : Nat} (h : j=index n) (p : Nat) :
    clock n<q.before n j p ∧ q.before n j p<q.after n j p ∧
      q.after n j p<clock (trial n j p) :=
  dates h p (ordered (q.sequence j)).1 (ordered (q.sequence j)).2

theorem gate {n j : Nat} (h : j=index n) (p : Nat) :
    q.signal n j p=decide (count n j p%4=0) := by
  obtain ⟨k,e,g⟩ := aligned h p
  rw [signal,before,after,g,g,←e]
  exact oriented_action (q.antiperiod j) k

theorem action {n j : Nat} (h : j=index n) :
    let y := q.stream (q.before n j 0)
    let z := q.stream (q.after n j 0)
    let bit := (!(state n).record j && !(state n).record (j+1))
    frame y (q.P*(q.after n j 0-q.before n j 0))=z ∧
      z (q.tag j)=(y (q.tag j) ^^ bit) := by
  refine ⟨q.continuous (Nat.le_of_lt (q.timely h 0).2.1),?_⟩
  dsimp only
  have e : q.signal n j 0=branch n j := q.gate h 0
  rw [inputs h,signal] at e
  rw [←e]
  simp

theorem first {n j : Nat} (h : j=index n) :
    let p := (branch n j).toNat
    p≤1 ∧ step n=trial n j p ∧ q.signal n j p=false ∧
      ∀ k<p, q.signal n j k=true := by
  have s : step n=trial n j (branch n j).toNat := by rw [h];rfl
  dsimp only
  cases b : branch n j
  · rw [b] at s
    exact ⟨by decide,s,(q.gate h 0).trans b,fun _ z => by contradiction⟩
  rw [b] at s
  have a : n/2^(j+1)%4=0 := of_decide_eq_true b
  refine ⟨by decide,s,?_,?_⟩
  · rw [q.gate h,count]
    exact decide_eq_false (by change ¬(n/2^(j+1)+1)%4=0;omega)
  intro k hk
  change k<1 at hk
  rw [show k=0 by omega]
  exact (q.gate h 0).trans b

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
