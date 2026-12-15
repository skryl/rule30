import Rule30.TwoSixValvePipeRun

/-!
Carry selected operand bits in parallel with the acceptance pulse.
A line of width i is enough for every requested bit, including
a one- or two-tick echo at the same stationary physical site.
The shift registers may start empty when the request is issued.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Log (cell address triple)

def shift (x : Nat → Bool) (b : Nat) : Nat → Nat → Bool
  | 0, t => x (b+t)
  | _+1, 0 => false
  | i+1, t+1 => shift x b i t

theorem passes (x : Nat → Bool) (b i t : Nat) : shift x b i (t+i)=x (b+t) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,shift,ih]

theorem armed_late (x : Nat → Bool) (b i t : Nat) (l : b≤t) :
    shift x b i (t+i-b)=shift x 0 i (t+i) := by
  rw [show t+i-b=t-b+i by omega,passes,passes,Nat.add_sub_of_le l,Nat.zero_add]

variable {s : Board} {u v : Port} {i a t k d : Nat}

/-- At a successful move, all selected channels may have started
at the very beginning of the successful request. -/
theorem Move.fresh (h : Move s u k d v) (x : Nat → Bool) (j : Nat) (l : j≤v.width) :
    shift x (u.now+k) j (v.now-(u.now+k))=shift x 0 j v.now := by
  obtain ⟨n,g,rfl⟩ := h
  have y : u.width≤n := by
    by_cases b : n<u.width
    · exact False.elim (Bool.noConfusion (g.1.symm.trans (cold b)))
    omega
  simp only [add] at l ⊢
  have z : u.now+k≤u.now+k+n+3-j := by omega
  have e := armed_late x _ j _ z
  rw [Nat.sub_add_cancel (by omega)] at e
  exact e

def live (s : Board) (j : Int) (t : Nat) := run s.row t (j+↑t)
def saved (s : Board) (u : Port) (j : Int) := shift (live s j) 0 u.width u.now
def raw (s : Board) (u : Port) (i : Nat) := saved s u (s.tap i)
def letter (s : Board) (u : Port) (o j : Nat) :=
  let f := raw s u
  let i := address o j
  Log.triple (f i) (f (i+1)) (f (i+2))

theorem saved_eq (s : Board) (i a : Nat) (j : Int) :
    saved s (station s i a) j=(s.after a).row j := by
  simp only [saved,station,passes,Nat.zero_add]
  rfl

theorem raw_eq (h : Calibrated s) (i a j : Nat) :
    raw s (station s i a) j=(s.after a).read j := by
  rw [raw,saved_eq,Board.read,h.stable]

theorem letter_eq (h : Calibrated s) (i a o j : Nat) :
    letter s (station s i a) o j=cell (s.after a) o j := by
  simp only [letter,raw_eq h,cell]

def delayed (s : Board) (u : Port) (j : Int) (n : Nat) :=
  shift (live s (j-↑n)) 0 (u.width-n) u.now

theorem delayed_eq (s : Board) (i a : Nat) (j : Int) (l : k≤i) :
    delayed s (station s i a) j k=run (s.after a).row k j := by
  simp only [delayed,station]
  rw [show a+i=a+k+(i-k) by omega,passes,Nat.zero_add,live,
    show j-↑k+↑(a+k)=j+↑a by omega]
  have g := congrFun (Ruler.add s.row a k) (j-↑k)
  rw [Ruler.frame,Ruler.frame,show j-↑k+↑(a+k)=j+↑a by omega,
    show j-↑k+↑k=j by omega] at g
  exact g

def answer (s : Board) (u : Port) (j : Nat) :=
  let site := s.tap j
  delayed s u site (Echo.delay (saved s u) site)

def parity (s : Board) (u : Port) (j : Nat) :=
  Echo.mask (saved s u) (s.tap j) ^^ answer s u j

theorem parity_eq (h : Calibrated s) (l : 2≤i) (a j : Nat) :
    parity s (station s i a) j=(s.after a).read j := by
  have e : saved s (station s i a)=(s.after a).row := funext (saved_eq s i a)
  rw [parity,answer,e]
  rw [delayed_eq _ _ _ _ (Nat.le_trans (Echo.bounds ..).2 l),Echo.local_sample,Board.read,h.stable]
  exact (show ∀ x y : Bool, (x ^^ (x ^^ y))=y by decide) _ _

end Rule30.Two.Six.Valve.Pipe
