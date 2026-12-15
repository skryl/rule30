import Rule30.DoubleTapePentFlashEnd

/-!
The input contains exactly the requested commands. Last, first
and intermediate output observations all use the same geometry.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
set_option Elab.async false

def load (p : Stream) (i : Nat) : Nat → Row
  | 0 => tail
  | n+1 => (p i).make (load p (i+1) n)
def floor (p : Stream) (n i : Nat) := load p i (n-i)
def input (p : Stream) (n : Nat) (s : State) : Row := fun j =>
  if j< -2 then floor p n 0 (j+2) else Pent.select (seed 4) s j
def Ready (p : Stream) (n i : Nat) (x : Row) (s : State) :=
  Down x (floor p n i) ∧ Mode x s

variable {p : Stream} {n i t k : Nat} {x : Row} {s : State}

theorem ready (p : Stream) (n : Nat) (s : State) : Ready p n 0 (input p n s) s := by
  refine ⟨?_,((seed_ready 4).select s).copy (fun _ _ => if_neg (by omega))⟩
  intro j hi
  rw [shift,input,if_pos (by omega),show j+ -2+2=j by omega]

theorem Ready.current (a : Ready p n i x s) (lt : i<n) :
    Down x ((p i).make (floor p n (i+1))) := by
  have d := a.1
  rwa [floor,show n-i=n-(i+1)+1 by omega,load] at d

theorem Ready.end (a : Ready p n n x s) : End x s := by
  have d := a.1
  rw [floor,Nat.sub_self,load] at d
  exact ⟨d,a.2⟩

theorem Ready.step (a : Ready p n i x s) (lt : i<n) :
    (p i).Trace x s ∧ Ready p n (i+1) (run x (p i).period) ((p i).next s) :=
  Loop.send (p:=p i) (a.current lt) a.2

theorem prepared (p : Stream) (n : Nat) (s : State) (le : i≤n) :
    Ready p n i (run (input p n s) (Stream.clock p i)) (Stream.state p s i) := by
  induction i with
  | zero => exact ready _ _ _
  | succ i ih =>
    rw [Stream.clock,run_add,Stream.state]
    exact ((ih (by omega)).step le).2

theorem terminal (p : Stream) (n : Nat) (s : State) :
    End (run (input p n s) (Stream.clock p n)) (Stream.state p s n) :=
  (prepared p n s (Nat.le_refl n)).end

theorem display (h : Regular k p) (s : State) (lt : i<n) :
    Seen k (run (input p n s) (date k i)) (Stream.state p s (i+1)) := by
  have a := prepared p n s (Nat.le_of_lt lt)
  rw [date_eq,←h.clock,run_add,Stream.state]
  exact emitted (a.current lt) a.2 (h i)

theorem report (h : Regular k p) (hi : k≤40) (n : Nat) (s q : State) (t : Nat) :
    (alarm k q).fires (run (input p n s) t) ↔
      ∃ i,i<n ∧ t=date k i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    obtain ⟨i,l,m⟩ := nearby hi t
    by_cases z : i<n
    · exact ⟨i,z,((display h s z).window l m).mp a⟩
    have y := Nat.mul_le_mul_left (period k) (Nat.le_of_not_lt z)
    rw [date_eq] at l
    have w : Stream.clock p n≤t+3456 := by rw [h.clock];unfold elapsed at l;omega
    exact False.elim (exclude (terminal p n s) w a)
  rintro ⟨i,l,rfl,e⟩
  exact (display h s l).read.mpr e

theorem single (p : Stream) (n : Nat) (j : Int) : input p n 0 j≠input p n 4 j ↔ j= -2 := by
  rw [input,input]
  split
  · simp;omega
  exact Pent.single _ _

theorem blank (p : Stream) (n : Nat) (s : State) (j : Int) (hi : 44≤j) :
    input p n s j=false := by rw [input,if_neg (by omega),Pent.blank _ _ hi]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
