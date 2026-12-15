import Rule30.DoubleRelayDriftResult

/-!
A second copy of X travels east as a single western difference.
Both copies are installed by linear offsets. A separate eastern
lane keeps Y readable even when this difference has passed the bank.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler Packet Plan.Packed

def lane (k : Nat) : Int := 70+1024*(k:Int)
def line (k y : Nat) : Int := lane k+512*(y:Int)
def back (r : Nat) : Int := -64-512*(r:Int)

def stock (k r y : Nat) : Row := fun j =>
  if j=line k y then true else Split.seed r y j
def seed (k r y : Nat) := Recurrent.toggle (stock k r y) (back r)

structure Lane (x : Row) (k r y : Nat) : Prop where
  mark : x (line k y)=true
  blank : ∀ j, lane k-2-512*(r:Int)≤j → j<line k y → x j=false

structure Board (x : Row) (k r y : Nat) : Prop where
  main : Split.Ready x r y
  right : Lane x k r y
  head : Has x (Split.line r) 4 1 ∨ Has x (Split.line r) 4 3

def Open (x : Row) (k r y : Nat) :=
  ∃ u, Board u k r y ∧ Rightmost x u (back r)

variable {x u : Row} {k r y : Nat}

theorem board (k r y : Nat) (a : r≤k) : Board (stock k r y) k r y := by
  constructor
  · constructor
    · intro j hj
      rw [stock,if_neg (by unfold line lane;unfold Split.line at hj;omega),(Split.setup r y).west _ hj]
    rw [stock,if_neg (by unfold Split.line line lane;omega),(Split.setup r y).mark]
  · constructor
    · rw [stock,if_pos rfl]
    intro j lo hi
    rw [stock,if_neg (by omega),Split.rightTail _ _ _ (by unfold Split.line;unfold lane at lo;omega)]
  left
  intro i hi
  rw [stock,if_neg (by unfold Split.line line lane;omega),Split.seed,
      if_neg (by unfold Split.line;omega)]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · rw [decide_eq_true (by omega)];rfl
  all_goals rw [decide_eq_false (by omega)];rfl

theorem setup (k r y : Nat) (a : r≤k) : Open (seed k r y) k r y := by
  refine ⟨_,board k r y a,(Recurrent.toggle_one _ _ _).mpr rfl,?_⟩
  intro j hj
  rw [seed,Recurrent.toggle,if_neg (by omega)]

theorem Lane.front (h : Lane x k r y) (t : Nat)
    (ok : 2*t≤512*r+512*y+2) :
    run x t (line k y-t)=true ∧
    ∀ j, lane k-2-512*(r:Int)+t≤j → j<line k y-t → run x t j=false := by
  induction t with
  | zero =>
    simp only [Int.natCast_zero,Int.sub_zero,Int.add_zero,run]
    exact ⟨h.mark,h.blank⟩
  | succ t ih =>
    obtain ⟨m,b⟩ := ih (by omega)
    have a : lane k-2-512*(r:Int)+t≤line k y-↑(t+1:Nat)-1 := by unfold line;omega
    constructor
    · rw [run,Rule30.step,b _ a (by omega),b _ (by omega) (by omega),
        show line k y-↑(t+1:Nat)+1=line k y-t by omega,m]
      rfl
    intro j lo hi
    rw [run,Rule30.step,b _ (by omega) (by omega),b _ (by omega) (by omega),
        b _ (by omega) (by omega)]
    rfl

theorem Lane.step (h : Lane x k (r+1) (y+1)) :
    Lane (run x 512) k r y := by
  have g := h.front 512 (by omega)
  rw [show line k (y+1)-↑(512:Nat)=line k y by unfold line;omega] at g
  exact ⟨g.1,fun _ _ b => g.2 _ (by omega) b⟩

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6000 in
private theorem returns (w : Nat) (e : w=1 ∨ w=3) :
    agree 4 (evolve (join 1 1024 0 w) 512) 3=true := by
  rcases e with rfl|rfl <;> decide +kernel

theorem Board.step (h : Board x k (r+1) (y+1)) :
    Board (run x 512) k r y := by
  refine ⟨h.main.step,h.right.step,Or.inr ?_⟩
  have z : Has x (Split.line r-512) 1024 0 := by
    intro i hi
    rw [Nat.zero_testBit,h.main.blank _ (by unfold Split.line;omega) (by unfold Split.line;omega)]
  have g : ∃ w, Has x (Split.line (r+1)) 4 w ∧ (w=1 ∨ w=3) := by
    rcases h.head with a|a
    · exact ⟨_,a,Or.inl rfl⟩
    exact ⟨_,a,Or.inr rfl⟩
  obtain ⟨w,p,e⟩ := g
  rw [show Split.line (r+1)=Split.line r-512+↑(1024:Nat) by unfold Split.line;omega] at p
  have v := ((z.append p).after (m:=4) 512 (by decide)).replace (by decide) (returns _ e)
  rw [show Split.line r-512+↑(512:Nat)=Split.line r by omega] at v
  exact v

theorem Open.step (h : Open x k (r+1) (y+1)) :
    Open (run x 512) k r y := by
  obtain ⟨u,b,d⟩ := h
  refine ⟨_,b.step,?_⟩
  rw [show back r=back (r+1)+↑(512:Nat) by unfold back;omega]
  exact d.after _

theorem Open.many (h : Open x k r y) (i : Nat) (a : i≤r) (b : i≤y) :
    Open (run x (512*i)) k (r-i) (y-i) := by
  induction i with
  | zero => simpa [run] using h
  | succ i ih =>
    have g := ih (by omega) (by omega)
    rw [show r-i=r-(i+1)+1 by omega,show y-i=y-(i+1)+1 by omega] at g
    rw [Nat.mul_succ,run_add]
    exact g.step

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
