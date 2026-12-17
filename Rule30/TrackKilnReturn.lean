import Rule30.TrackKilnEdit
import Rule30.Cascade

/-!
A dyadic return of the entire array at once, including the gates in
front of all records. A comparison made at the first write persists
to the same returning gates. Intermediate copies need not be blank.
Every measurement is along a ray of slope +1.
-/
namespace Rule30.TrackKiln
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A uniform upper bound for one period. No search through orbits. -/
def lag (n k : Nat) := 2^(68*n)*k
def Clear (x : Row) (n : Nat) := ∀j,17+site n≤j → x j=false

theorem clear (w : Word) : Clear (run (load w) 17) w.length := by
  intro j e
  have h : ∀i,site w.length-1<i → load w i=false :=
    fun i l => finite _ _ (Or.inr (by omega))
  have q := Cascade.ahead (load w) _ h 17 (site w.length-1+17-j) (by omega)
  rw [Cascade.frame,show site w.length-1+↑(17:Nat)-(site w.length-1+17-j)=j by omega] at q
  exact q

variable {x : Row} {w : Word} {n : Nat}

theorem Clear.inject (h : Clear x n) (u v : Nat → Bool) : Clear (TrackKiln.inject x n u v) n := by
  intro j e
  rw [untouched,h _ e]
  intro i l
  unfold site at *
  omega

theorem Clear.shift (h : Clear x n) (j : Int) (e : 17≤j) (k : Nat) :
    run x (lag n k) (j+lag n k)=x j := by
  induction k with
  | zero => simp [lag,run]
  | succ k ih =>
    let b := 17+site n-1
    have t : ∀i,b<i → x i=false := fun i l => h i (by unfold b at l;omega)
    have q := Cascade.prefix_period x b t (68*n) (lag n k) (b-j)
      (by unfold b site;omega)
    rw [Cascade.frame,Cascade.frame,
      show b+↑(lag n k+2^(68*n):Nat)-(b-j)=j+↑(lag n k+2^(68*n):Nat) by omega,
      show b+↑(lag n k)-(b-j)=j+↑(lag n k) by omega,ih] at q
    rwa [show lag n (k+1)=lag n k+2^(68*n) by rw [lag,lag,Nat.mul_succ]]

theorem Store.again (h : Store x 17 w) (c : Clear x w.length) (k : Nat) :
    Store (run x (lag w.length k)) (17+lag w.length k) w := by
  intro i a e
  rw [←h i a e]
  apply List.ext_getElem
  · simp
  intro j _ _
  rw [get_slice,get_slice,
    show (17:Int)+↑(lag w.length k)+site i+j=17+site i+j+↑(lag w.length k) by omega,
    c.shift _ (by unfold site;omega)]

theorem stored (w : Word) (k : Nat) :
    Store (run (load w) (17+lag w.length k)) (17+lag w.length k) w := by
  rw [run_add]
  exact (enters w).stage.again (clear w) k

/-- At every return the full intermediate tape and the independently
written second result both occur in source order. -/
theorem again (P w : Word) (k : Nat) :
    let d := lag w.length k
    sample (run (load w) (17+d)) 68 12 (35+d) w.length=(after P w (8*w.length)).tape ∧
    sample (run (load w) (30+d)) 136 8 (30+d) ((w.length+1)/2)=(after P w (20*w.length)).tape := by
  dsimp only
  have a := (stored w k).record.collect
  have b := (stored w k).next.collect
  rw [show (17:Int)+↑(lag w.length k)+18=35+↑(lag w.length k) by omega] at a
  rw [←run_add,show 17+lag w.length k+13=30+lag w.length k by omega,
    show (17:Int)+↑(lag w.length k)+13=30+↑(lag w.length k) by omega] at b
  rw [sourceWrite,sourceRead,←Track.thin_length]
  exact ⟨a,b⟩

/-- A replacement made *once*, at tick 17, reaches every later read.
The western guards and all unselected cells were left untouched. -/
theorem replaced (P w v : Word) (l : v.length=w.length) (k : Nat) :
    let d := lag w.length k
    let y := put (run (load w) 17) v
    sample (run y d) 68 12 (35+d) w.length=(after P v (8*w.length)).tape ∧
    sample (run y (d+13)) 136 8 (30+d) ((w.length+1)/2)=(after P v (20*w.length)).tape := by
  dsimp only
  have c : Clear (put (run (load w) 17) v) v.length := by
    rw [put]
    apply Clear.inject
    rw [l]
    exact clear w
  have h := ((enters w).stage.put v l).again c k
  rw [←l]
  have a := h.record.collect
  have b := h.next.collect
  rw [show (17:Int)+↑(lag v.length k)+18=35+↑(lag v.length k) by omega] at a
  rw [←run_add,show (17:Int)+↑(lag v.length k)+13=30+↑(lag v.length k) by omega] at b
  rw [sourceWrite,sourceRead,←Track.thin_length]
  exact ⟨a,b⟩

end Rule30.TrackKiln
