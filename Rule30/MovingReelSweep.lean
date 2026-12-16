import Rule30.MovingReelStage

/-! A finite patch between zero backgrounds suffices. The observations
use the ordinary unedited dynamics. A separate comparison changes
one site at tick eleven while preserving the entire loaded program. -/
namespace Rule30.MovingReel

def edge (n : Nat) : Int := -114-15048*5*(↑n+1)
def board (s : Source) (n : Nat) : Row := fun i =>
  if edge n≤i then schedule s n i else false

theorem finite (s : Source) (n : Nat) (i : Int) (l : i<edge n ∨ 57≤i) :
    board s n i=false := by
  unfold board
  split
  · rw [schedule,layout,if_neg (by omega),if_neg (by omega)]
  rfl

private theorem cone {x y : Row} {d : Int} (h : ∀ i, d≤i → x i=y i)
    (t : Nat) (i : Int) (l : d+↑t≤i) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem kept (s : Source) (n : Nat) (i : Int) (l : edge n≤i) :
    board s n i=schedule s n i := if_pos l

theorem firstValue (s : Source) (n : Nat) : run (board s n) 11 (-1)=value s 0 :=
  (cone (kept s n) 11 (-1) (by unfold edge;omega)).trans (scheduled s n).first

theorem bounded (s : Source) (n i : Nat) (e : Bool) (u : i≤5*(n+1)) (j : Int) (l : 0≤j) :
    atMap (board s n) e i j=atMap (schedule s n) e i j := by
  have g : ∀ r,edge n+11≤r → launch (board s n) e r=launch (schedule s n) e r := by
    intro r hr
    rw [launch,launch,edit,edit,cone (kept s n) 11 r hr]
  exact cone g _ _ (by unfold edge site;omega)

theorem reduced {s : Source} {n i : Nat} {e a b c : Bool} (u : i≤5*(n+1))
    (r : Read (atMap (schedule s n) e i) a b c) :
    Read (atMap (board s n) e i) a b c := by
  rw [Read,bounded s n i e u 4 (by decide),bounded s n i e u 6 (by decide),
    bounded s n i e u 7 (by decide)]
  exact r

theorem transfer {s p : Source} {n k : Nat} {e : Bool} (l : k<n)
    (v : Window (atMap (schedule s n) e (slot k)) (atMap (schedule s n) e (slot k+1)) p k) :
    Window (atMap (board s n) e (slot k)) (atMap (board s n) e (slot k+1)) p k :=
  ⟨reduced (by unfold slot;omega) v.1,reduced (by unfold slot;omega) v.2⟩

def physical (x : Row) (m : Nat) : Row := fun j => run x (tick m) (site m j)

theorem sweep (s : Source) {n k : Nat} (l : k<n) :
    Window (physical (board s n) (slot k)) (physical (board s n) (slot k+1)) s k := by
  have h := transfer l ((scheduled s n).sweep l)
  rw [atMap.raw,atMap.raw] at h
  exact h

theorem neighboring (w : Nat → Bool) {n k : Nat} (l : k<n) :
    let x := board (letters w) n
    let f := fun j => rule (w j) (w (j+1)) (w (j+2))
    run x 11 (-1)=f 0 ∧
    Read (physical x (slot k)) (f k) (f (k+1)) (f (k+2)) ∧
    Read (physical x (slot k+1)) (f (k+1)) (f (k+2)) (rule (f k) (f (k+1)) (f (k+2))) :=
  ⟨firstValue (letters w) n,sweep (letters w) l⟩

theorem causal (s : Source) {n : Nat} (l : 0<n) :
    let x := board s n
    atMap x true 9 4=(!run x 11 (-1)) ∧
    (atMap x true 10 7 ≠ physical x 10 7 ↔ value s 1=true ∧ value s 2=true) := by
  have q := transfer l ((scheduled s n).measure true l)
  have r := (sweep s l).2.2.2
  dsimp only
  constructor
  · have a := q.1.1
    rw [sourceAt.first,Bool.xor_true,←firstValue s n] at a
    exact a
  have b := q.2.2.2
  rw [result,sourceAt.first,Bool.xor_true,sourceAt.other,sourceAt.other] at b
  change physical (board s n) 10 7=result s 0 at r
  change atMap (board s n) true 10 7=_ at b
  rw [b,r,result]
  exact (show ∀ f a c : Bool, rule (!f) a c≠rule f a c ↔ a=true ∧ c=true by decide) _ _ _

end Rule30.MovingReel
