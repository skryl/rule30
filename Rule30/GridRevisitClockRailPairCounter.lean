import Rule30.GridRevisitClockRailPairPass

/-!
Counter and enable controls with a vertical two-sample detector.
The row loader uses the command count and the requested bound.
It does not run the counter.
-/
namespace Rule30.Grid.Revisit.ClockRail.Pair
open Cap
open HiddenTile.Restart (Past Bar)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 1500

variable {x y : Row} {w p r t m : Nat}
open Machine (Cmd Safe value legal length delay ticks)

def layers (m c : Nat) := max (c+36) ((15*c+2*delay m+450)/218)
def start (m c : Nat) := length m+218*layers m c-15*c-delay m-1
def finish (m c : Nat) := delay m+15*c+495*layers m c-232
def base (u : List Cmd) (c : Nat) (b : Bool) :=
  close (Machine.board (start u.length c) u b) 11 (finish u.length c)
def expand (l : Nat) (u : List Cmd) := u.flatMap (List.replicate l)
def board (l c : Nat) (u : List Cmd) (b : Bool) := base (expand l u) c b

theorem layout (m c : Nat) :
    Layout (start m c) (length m) (delay m) 11 (finish m c) (layers m c) c := by
  have k : c+36≤layers m c := Nat.le_max_left _ _
  have a : (15*c+2*delay m+450)/218≤layers m c := Nat.le_max_right _ _
  have d : 4≤delay m := by unfold delay;omega
  unfold finish start
  refine ⟨by omega,by omega,by omega,k,?_⟩
  unfold delay ticks
  omega

variable {l c i j z : Nat} {u : List Cmd} {b : Bool}

theorem repeat_command (a : Cmd) (l : Nat) (h : legal i a) :
    Safe (l*i) (List.replicate l a) ∧
    value (l*i) (List.replicate l a)=l*Machine.step i a := by
  have g : a.1=true ∨ a.2=true ∨ l≤l*i := by
    by_cases e : 1≤i
    · exact Or.inr (Or.inr (Nat.le_mul_of_pos_right _ e))
    rcases a with ⟨_|_,_|_⟩ <;> simp [legal] at * <;> omega
  obtain ⟨p,q⟩ := Machine.copies a (l*i) l g
  refine ⟨p,q.trans ?_⟩
  rcases a with ⟨_|_,_|_⟩ <;>
    simp [Machine.step,Machine.shift,Nat.mul_sub,Nat.mul_add] <;> omega

theorem repeat_ok (l : Nat) (h : Safe i u) :
    Safe (l*i) (expand l u) ∧ value (l*i) (expand l u)=l*value i u := by
  induction u generalizing i with
  | nil => exact ⟨trivial,rfl⟩
  | cons a u ih =>
    rw [Safe] at h
    obtain ⟨q,g⟩ := repeat_command a l h.1
    rw [show expand l (a::u)=List.replicate l a ++ expand l u by rfl,
      Machine.safe_append,Machine.value_append,g,value]
    exact ⟨⟨q,(ih h.2).1⟩,(ih h.2).2⟩

theorem size (l : Nat) (u : List Cmd) : (expand l u).length=l*u.length := by
  induction u with
  | nil => simp [expand]
  | cons a u ih =>
    rw [show expand l (a::u)=List.replicate l a ++ expand l u by rfl,
      List.length_append,List.length_replicate,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem delivers (h : Safe 0 u) (l c : Nat) (b : Bool) :
    Line (Machine.board (start (l*u.length) c) (expand l u) b)
      (start (l*u.length) c) (length (l*u.length)) (delay (l*u.length)) 11
      (l*value 0 u) b := by
  have g := repeat_ok l h
  rw [Nat.mul_zero] at g
  have e := Machine.delivers (start (l*u.length) c) b g.1
  rw [size,g.2] at e;exact e

theorem positive (h : Safe 0 u) (e : c=l*value 0 u+218*j+44) :
    report (board l c u false) (finish (l*u.length) c-1913-10695*j) := by
  rw [board,base,size]
  exact scale (layout _ _) (delivers h l c false) e

theorem negative (h : Safe 0 u) (v : c+34≤l*value 0 u ∨ b=true) :
    ¬rings (board l c u b) := by
  rw [board,base,size]
  exact late (layout _ _) (delivers h l c b) v

theorem test (h : Safe 0 u) (z : Nat) (b : Bool) :
    rings (board 218 (218*z+44) u b) ↔ b=false ∧ value 0 u≤z := by
  constructor
  · intro e
    have g : ¬(218*z+44+34≤218*value 0 u ∨ b=true) := fun v => negative h v e
    cases b <;> simp at * <;> omega
  rintro ⟨rfl,v⟩
  exact (positive (j:=z-value 0 u) h (by omega)).detect

theorem zero (h : Safe 0 u) (b : Bool) :
    rings (board 78 44 u b) ↔ b=false ∧ value 0 u=0 := by
  constructor
  · intro e
    have g : ¬(44+34≤78*value 0 u ∨ b=true) := fun v => negative h v e
    cases b <;> simp at * <;> omega
  rintro ⟨rfl,v⟩
  exact (positive (j:=0) h (by omega)).detect

end Rule30.Grid.Revisit.ClockRail.Pair
