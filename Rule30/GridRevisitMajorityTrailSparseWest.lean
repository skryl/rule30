import Rule30.GridRevisitMajorityTrailSparseInput

/-!
A wider spacing restores any fixed number of additional western sites. Their contents are arbitrary. The restoration holds at each report on the same unedited orbit.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

variable {q : Clock} {f : Data} {w : Nat}

def Wall (q : Clock) (w : Nat) :=
  ∀(d : Nat) (x : Row), (∀j : Int,2*d<j → x j=false) →
    ∀i : Int,-↑w≤i → i<2*d → frame x (q.gap d) i=x i

def period (w d : Nat) := 2^(w+2*d)

theorem wide (w d : Nat) (x : Row) (b : ∀j : Int,2*d<j → x j=false)
    (i : Int) (l : -↑w≤i) (_r : i<2*d) : frame x (period w d) i=x i := by
  let j : Int := 2*d-1
  have tail : ∀k : Int,k<0 → Cascade.frame x j (0+1) k=Cascade.frame x j 0 k := by
    intro k a
    rw [Cascade.update,Cascade.frame,Cascade.frame,Cascade.frame,run,
      b (j+↑(0:Nat)-(k-1)) (by unfold j;omega),
      b (j+↑(0:Nat)-(k-2)) (by unfold j;omega)]
    simp
  have a := Cascade.repeat_from_tail _ _ _ _ tail (w+2*d) 0 (j-i) (by unfold j;omega)
  simpa [Cascade.frame,frame,period,show j-(j-i)=i by omega,
    show j+↑(2^(w+2*d):Nat)-(j-i)=i+↑(2^(w+2*d):Nat) by omega,run] using a

def clock (w : Nat) : Clock where
  gap := period w
  law d := ⟨Nat.two_pow_pos _,fun x b i l r=>wide w d x b i (by omega) r⟩

theorem restores (w : Nat) : Wall (clock w) w := wide w

theorem Wall.reload (law : Wall q w)
    (h : ∀j : Int,2*d<j → j<2*↑(d+q.gap d:Nat) → x j=false)
    (l : -↑w≤i) (r : i<2*d) : frame x (q.gap d) i=x i := by
  let y : Row := fun j => if j≤2*d then x j else false
  have e : frame x (q.gap d) i=frame y (q.gap d) i := by
    apply agree
    intro j a b
    unfold y;split
    · rfl
    exact h _ (by omega) (by omega)
  rw [e,law d y (by intro j u;exact if_neg (by omega)) i l r]
  exact if_pos (by omega)

theorem Ready.retained (h : Ready q x f k) (law : Wall q w)
    (l : -↑w≤i) (r : i<0) : frame x (date q k) i=x i := by
  induction k generalizing x f with
  | zero => rw [date,Ruler.origin]
  | succ k ih =>
    rw [date,Nat.add_comm,Ruler.add,ih h.collapse]
    exact law.reload (h.quiet k (by omega)) l (by omega)

def wire (q : Clock) (f : Data) (stock : Row) : Row :=
  fun j=>if j<0 then stock j else input q f j

theorem installed (q : Clock) (f : Data) (stock : Row) (k : Nat) :
    Ready q (wire q f stock) f k := by
  have e:=prepared q f k
  constructor
  · intro i l
    have g:=nonnegative q i
    rw [wire,if_neg (by omega),e.raw i l]
  intro i l j a b
  have g:=nonnegative q i
  rw [wire,if_neg (by omega),e.quiet i l j a b]

theorem gate (w : Nat) (f : Data) (stock : Row) (k : Nat) :
    frame (wire (clock w) f stock) (date (clock w) k) 0=parity f k ∧
      ∀i : Int,-↑w≤i → i<0 →
        frame (wire (clock w) f stock) (date (clock w) k) i=stock i := by
  have h:=installed (clock w) f stock k
  constructor
  · simpa [frame] using h.report
  intro i l r
  rw [h.retained (restores _) l r,wire,if_pos r]

end Rule30.Grid.Revisit.Majority.Trail.Sparse
