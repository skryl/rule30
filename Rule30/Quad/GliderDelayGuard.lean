import Rule30.Quad.GliderDelayPhase

/-!
Test the weight of a word against any chosen k. On a miss, the
physical probe reads and clears a nearer one. On a hit it reaches
the independent payload. No comparison is supplied at runtime.
-/
namespace Rule30.Quad.Glider.Delay
open Ruler
open HeadContact (Stops Reaches Clear probe write stops_iff reaches_iff)

/-- One payload cell at depth B. -/
def cell (B : Nat) (b : Bool) : Row := fun j => if j= -(B:Int) then b else false

/-- The receiver does not depend on the input bits. -/
def config (n k B : Nat) (b : Bool) (v : Row) :=
  prepare n k B (cell B b) v

def launch (w : List Bool) (k B : Nat) (b : Bool) (v : Row) :=
  arrive w (config w.length k B b v)

def visit (w : List Bool) (k B : Nat) (b : Bool) (v : Row) (i r : Nat) :=
  frame (launch w k B b v) (period w.length i*r)

variable {k i r B m : Nat} {w : List Bool} {b : Bool} {v : Row}

theorem atLaunch (w : List Bool) (k B : Nat) (b : Bool) (v : Row) (i r : Nat) :
    visit w k B b v i r=
      frame (start w (config w.length k B b v)) (elapsed w+period w.length i*r) := by
  rw [add]
  rfl

theorem again (w : List Bool) (k B : Nat) (b : Bool) (v : Row) (i r : Nat)
    (j : Int) (lo : -(i:Int)≤j) : visit w k B b v i r j=launch w k B b v j := by
  rw [atLaunch]
  exact repeats _ _ _ _ _ _ lo

theorem pulse (w : List Bool) (k B : Nat) (b : Bool) (v : Row) (i r : Nat) :
    visit w k B b v i r 0=true := by
  rw [again _ _ _ _ _ _ _ _ (by omega)]
  exact source _ _

/-- The arithmetic branch is determined by the initial register
alone. The read and write below are literal cells of the orbit. -/
theorem hit (ok : count w=k) (pos : 0<B) (b : Bool) (v : Row) :
    Reaches (launch w k B b v) 0 B ∧
    probe (launch w k B b v) 0 B=b ∧ write (launch w k B b v) 0 B=(!b) := by
  have h : launch w k B b v 0=true := source _ _
  have data (j : Int) (lo : -(B:Int)≤j) (hi : j<0) :
      launch w k B b v j=cell B b j := load ok B (cell B b) v j lo hi
  have a : Clear (launch w k B b v) 0 B := by
    intro j lo hi
    rw [data j (by omega) hi,cell,if_neg (by omega)]
  rw [a.read h pos,a.complement h pos,data _ (by omega) (by omega),cell,if_pos (by omega)]
  exact ⟨(reaches_iff h).2 a,rfl,rfl⟩

theorem miss (gap : count w=k+2^i*(2*m+1) ∨ k=count w+2^i*(2*m+1))
    (space : address i<B) (b : Bool) (v : Row) (l r : Nat) (room : address i≤l) :
    Stops (visit w k B b v l r) 0 (address i) ∧
    write (visit w k B b v l r) 0 (address i)=false := by
  let x := visit w k B b v l r
  let u := config w.length k B b v
  have a : Rightmost (frame u (elapsed w)) ground (-(address i:Int)) :=
    mismatch gap (by omega : address i≤B) (u:=cell B b) (by
      intro j lo _
      rw [cell,if_neg (by omega)]) v
  have sameBelow (j : Int) (lo : -(address i:Int)≤j) (hi : j<0) :
      x j=frame u (elapsed w) j := by
    apply (again w k B b v l r j (by omega)).trans
    exact reference u (high _ _ _ _ _) w j hi
  have clear : Clear x 0 (address i) := by
    intro j lo hi
    rw [sameBelow _ (by omega) hi,a.2 _ (by omega),ground,if_pos hi]
  have pos := positive i
  have foot : x (0-↑(address i))=true := by
    rw [sameBelow _ (by omega) (by omega),Int.zero_sub]
    have left := a.1
    rw [show ground (-(address i:Int))=false by rw [ground,if_pos (by omega)]] at left
    exact (show ∀ r : Bool,r≠false → r=true by decide) _ left
  have h : x 0=true := pulse ..
  exact ⟨(stops_iff h pos).2 ⟨clear,foot⟩,by
    change write x 0 (address i)=false
    rw [clear.complement h pos,foot];rfl⟩

theorem discrepancy (small : k≤w.length) (ne : count w≠k) :
    ∃ i m, (count w=k+2^i*(2*m+1) ∨ k=count w+2^i*(2*m+1)) ∧
      address i<92*w.length := by
  let d := count w-k+(k-count w)
  have h := bounded w
  obtain ⟨i,m,eq⟩ := decompose d (by unfold d;omega)
  have lo : 2^i≤2^i*(2*m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hi := (bounds i).2
  unfold d at eq
  exact ⟨i,m,by omega,by omega⟩

/-- On every miss the scan keeps stopping earlier than the payload.
The claim concerns the launch and directed probe, and does not assert
that every deeper cell remains unchanged. -/
theorem denied (small : k≤w.length) (ne : count w≠k) (space : 92*w.length≤B)
    (b : Bool) (v : Row) (l r : Nat) (room : 92*w.length≤l) :
    ¬Reaches (visit w k B b v l r) 0 B := by
  obtain ⟨i,m,gap,hi⟩ := discrepancy small ne
  have blocked := (miss gap (B:=B) (by omega) b v l r (by omega)).1
  intro reaches
  have h := reaches (address i) (positive _) (by omega)
  rw [blocked.2] at h
  contradiction

theorem selected (small : k≤w.length) (space : 92*w.length≤B) (pos : 0<B)
    (b : Bool) (v : Row) : Reaches (launch w k B b v) 0 B ↔ count w=k := by
  constructor
  · intro h
    by_cases e : count w=k
    · exact e
    have a := denied small e space b v B 0 space
    rw [visit,Nat.mul_zero,origin] at a
    exact (a h).elim
  intro e
  exact (hit e pos b v).1

theorem finite (w : List Bool) (k B : Nat) (b : Bool) (j : Int)
    (far : j< -(B:Int) ∨ ↑(extent w.length)≤j) :
    start w (config w.length k B b Hidden.blank) j=false := by
  rcases far with left|hi
  · rw [start,if_pos (by omega),config,prepare,if_pos left]
    rfl
  exact right w _ _ hi

end Rule30.Quad.Glider.Delay
