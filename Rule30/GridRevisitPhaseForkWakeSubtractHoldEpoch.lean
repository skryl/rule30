import Rule30.GridRevisitPhaseForkWakeSubtractHoldDenseRead

/-!
A raw countdown and a separate delayed payload. At the known nominal
epoch and every 272 ticks thereafter, a pair is (0,1) while the count
is positive. It becomes (0,0) at exhaustion. The payload arrives on
those same two rays fourteen ticks later. Any infinite serial operand
can be attached to the first decision, independent of count and payload.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch
open HiddenTile (Strip)
open Ruler (frame)
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open TrackSpool.Quotient.Delay
open LampStop.Octave.Half.Band (Idle)
open Dense (mount pivot mark clock)
set_option maxHeartbeats 3500000

def date (t m : Nat) := mark t+272*m
def Status (x : Row) (j : Int) (t k : Nat) (c : Bool) :=
  Idle (clock t) x (pivot j) (date t k) ∧
  Strip (frame x (date t k)) (pivot j) (Table.size false c c) (Table.detail false c c)
def layer (j : Int) (t : Nat) (v : Tape) :=
  rewind (clock t) (mark t) (Time.west (LampStop.Borrow.Drum.western (pivot j) v) (pivot j))
def board (x : Row) (j : Int) (p t : Nat) (v : Tape) : Row := fun i =>
  if i<pivot j then layer j t v (pivot j-1-i).toNat else mount x j p t i
def offset (j : Int) (t : Nat) (r : Int) := pivot j+2*↑(mark t)-r
def load (x : Row) (j : Int) (p t : Nat) (v : Tape) (r : Int) : Row := fun i =>
  board x j p t v (i+offset j t r)
def site (r : Int) (t m : Nat) := r-↑(mark t)+272*↑m

variable {x y : Row} {j : Int} {p t k m : Nat} {c : Bool}

theorem Status.congr (h : Status x j t k c) (e : ∀i,pivot j≤i → y i=x i) :
    Status y j t k c := by
  constructor
  · intro n l
    obtain ⟨q,f,g⟩ := h.1 n l
    refine ⟨q,?_,g⟩
    intro i w
    rw [Ruler.same e n _ (by omega)]
    exact f i w
  intro i w
  rw [Ruler.same e _ _ (by omega)]
  exact h.2 i w

theorem built (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) :
    Status (board x j p t v) j t k c := by
  have a : Status (mount x j p t) j t k c := (Dense.mounted h).2
  refine a.congr ?_
  intro i l
  rw [board,if_neg (by omega)]

theorem Status.tick (h : Status x j t k c) (l : m≤k) :
    let y := frame x (date t m)
    y (pivot j)=false ∧ y (pivot j+1)=decide (m<k) := by
  dsimp only
  by_cases e : m=k
  · subst m
    have a := h.2 0 (by cases c<;>decide)
    have b := h.2 1 (by cases c<;>decide)
    rw [Int.natCast_zero,Int.add_zero] at a
    rw [decide_eq_false (by omega)]
    exact ⟨a.trans (by cases c<;>decide),b.trans (by cases c<;>decide)⟩
  obtain ⟨q,z,w⟩ := (h.1 (date t m) (by unfold date;omega)).small
  have y : clock t (date t m)=2 := by
    rw [clock,Table.clock,show (Table.back (t+2438)+date t m)%68=25 by
      unfold Table.back date mark;omega]
    decide
  rw [y] at w
  have r := (by decide : ∀q : Fin 4,HiddenFollow.Phase.eff q.val=2 →
    q.val.testBit 0=false ∧ q.val.testBit 1=true) q w
  have a := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [decide_eq_true (by omega)]
  exact ⟨a.trans r.1,(z 1 (by decide)).trans r.2⟩

theorem Status.payload (h : Status x j t k c) :
    let y := frame x (date t k+14)
    y (pivot j)=false ∧ y (pivot j+1)=c := by
  have s : Strip (frame x (date t k)) (pivot j) (First.pad.width+Table.size false c c)
      (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.advance,Nat.zero_add,Nat.pow_zero,Nat.one_mul,
      Nat.add_zero] using h.2
  have z := (First.pad.fly First.valid s).2
  have a := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  dsimp only
  rw [Ruler.add]
  exact ⟨a.trans (by cases c<;>decide),(z 1 (by decide)).trans (by cases c<;>decide)⟩

theorem countdown (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (r : Int)
    (l : m≤k) :
    let y := run (load x j p t v r) (date t m)
    y (site r t m)=false ∧ y (site r t m+1)=decide (m<k) := by
  have z := (built h v).tick l
  dsimp only
  unfold load
  simp only [Stream.shift,frame,
    show site r t m+offset j t r=pivot j+↑(date t m) by unfold site offset date;omega,
    show site r t m+1+offset j t r=pivot j+1+↑(date t m) by unfold site offset date;omega] at z ⊢
  exact z

theorem payload (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (r : Int) :
    let y := run (load x j p t v r) (date t k+14)
    y (site r t k+14)=false ∧ y (site r t k+15)=c := by
  have z := (built h v).payload
  dsimp only
  unfold load
  simp only [Stream.shift,frame,
    show site r t k+14+offset j t r=pivot j+↑(date t k+14:Nat) by unfold site offset date;omega,
    show site r t k+15+offset j t r=pivot j+1+↑(date t k+14:Nat) by unfold site offset date;omega] at z ⊢
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch
