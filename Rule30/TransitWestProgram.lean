import Rule30.TransitWestPort

/-!
Prepare a common receiver for any class with a shared visible history.
Choose the desired left half-line at tick n. Solve backwards, keeping
the two source cells at each step and solving every earlier cell by XOR.
The synchronizing period-28 carrier bounds the length of the initial patch.
-/
namespace Rule30.Transit.West
open Carrier (ray Agree)
open Commands (Op Tail undo)

def shift (y : Row) (c : Int) : Row := fun j => y (j+c)

theorem shift_ray (x : Row) (c : Int) (t : Nat) :
    ray (shift x c) t = shift (ray x t) c := by
  induction t with
  | zero => funext j; simp [shift,ray,run]
  | succ t ih =>
    funext j
    rw [Carrier.advance,ih,shift,shift,shift,shift,Carrier.advance]
    rw [show j-2+c=j+c-2 by omega, show j-1+c=j+c-1 by omega]

/-- At this step the source starts at c. Invert from c+1 to the left. -/
def previous (y : Row) (c : Int) (q : Op) : Row :=
  shift (undo q (shift y (c+1))) (-(c+1))

theorem previous_pair (y : Row) (c : Int) (q : Op) :
    (previous y c q c,previous y c q (c+1))=q := by
  have eq := Commands.prepared q (shift y (c+1)) 0
  simp only [Commands.pair,Commands.back,Int.ofNat_zero,Int.neg_zero] at eq
  rw [previous,shift,shift,show c+-(c+1)=0-1 by omega,show c+1+-(c+1)=0 by omega]
  exact eq

theorem correct (y : Row) (c : Int) (q : Op) :
    Agree (c+1) (ray (previous y c q) 1) y := by
  intro j hj
  rw [previous,shift_ray,shift,Commands.advance_undo _ _ _ (by omega),shift]
  congr 1
  omega

/-- Work backwards from tick n to tick zero. -/
def build (x : Row) (d a : Int) : Nat → Row → Row
  | 0, y => y
  | n+1, y => build x d a n (previous y (a+2*n) (pair x d n))

def prepare (x : Row) (d a : Int) (n : Nat) (goal data : Row) : Row :=
  attach a (build x d a n goal) data d

variable {x data y : Row} {a d : Int} {n k : Nat}

theorem reach (h : Common x data d n) (a : Int) (y : Row) :
    Agree (a+2*n-1) (ray (prepare x d a n y data) n) y := by
  induction n generalizing y with
  | zero =>
    intro j hj
    simp [prepare,build,ray,run,attach,show j<a by omega]
  | succ n ih =>
    let c := a+2*(n:Int)
    let b := previous y c (pair x d n)
    let z := prepare x d a n b data
    have l : Agree (c-1) (ray z n) b := ih (fun t ht => h t (by omega)) _
    have e : visible (ray z n c,ray z n (c+1))=visible (b c,b (c+1)) := by
      have src : Supplies z a data d := supplies a _ data d
      rw [show (ray z n c,ray z n (c+1))=pair data d n from src.at_pair n,
        show (b c,b (c+1))=pair x d n from previous_pair ..]
      exact (h n (by omega)).symm
    intro j hj
    have l' : j≤c+1 := by unfold c; omega
    exact (show ray z (n+1) j = ray b 1 j by rw [Carrier.add];exact forward l e j l').trans
      (correct y c (pair x d n) j l')

theorem finite (h : Tail y k n) (room : -(↑(28*k):Int)≤a+1) :
    Tail (build x d a n y) (k+n) 0 := by
  induction n generalizing k y with
  | zero => exact h
  | succ n ih =>
    rw [build,show k+(n+1)=k+1+n by omega]
    apply ih (k:=k+1) _ (by omega)
    apply Commands.restore
    intro i hi
    exact (correct y (a+2*n) (pair x d n) _ (by omega)).trans (h i hi)

/-- Fixed phase at both ends. At most 28(k+n) cells of initial
left tail need to be supplied when the prescribed goal has budget k. -/
theorem left (h : Tail y k n) (room : -(↑(28*k):Int)<a) (j : Int)
    (lo : j≤-(↑(28*(k+n)):Int)) :
    prepare x d a n y data j=Carrier.background j := by
  rw [prepare,attach,if_pos (by omega)]
  have q := finite (x:=x) (d:=d) (a:=a) h (by omega) (-j).toNat (by omega)
  simp only [Commands.edge,ray,run,Int.ofNat_zero,Int.sub_zero,
    show -(↑(-j).toNat:Int)=j by omega] at q
  exact q

end Rule30.Transit.West
