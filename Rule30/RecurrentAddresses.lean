import Rule30.RecurrentSignal

/-!
Select a sparse subsequence of the gates. A power-of-two return
of all earlier addresses makes them readable at the same time as
the next gate. These addresses are fixed in coordinates moving right
one site per tick.
-/
namespace Rule30.Recurrent.Line

def span (k : Nat) := 1800+38*k
def wait (k : Nat) := 32*2^(span k)

def epoch : Nat → Nat
  | 0 => 0
  | k+1 => epoch k + wait (epoch k)

def address (k : Nat) : Int := 68-19*(epoch k:Int)
def place (k : Nat) : Int := address k + 2
def fetch (x : Row) (k : Nat) : Row := fun i => x (i-19*(epoch k:Int))
def snapshot (x : Row) (k : Nat) : Row := Ruler.frame x (13*epoch k)

def firstRow (a b : Bool) := Ruler.frame (frame (source a b) 32) 3

theorem initial_live (a b : Bool) : Live (firstRow a b) (a && b) :=
  ⟨_,launch a b,rfl⟩

def Blank (x : Row) := ∀ j : Int, 864 ≤ j → x j = false

theorem located (a b : Bool) (t : Nat) (i : Int) :
    Ruler.frame (firstRow a b) t i =
      run (source a b) (419+t) (i-189+(t:Int)) := by
  unfold firstRow
  rw [← Ruler.add]
  unfold Ruler.frame frame
  rw [translate,← run_add]
  congr 1 <;> omega

theorem initial_blank (a b : Bool) : Blank (firstRow a b) := by
  intro j hj
  have bnd : ∀ i : Int, 255 < i → source a b i = false :=
    fun i hi => seed_right _ _ _ (by omega)
  have q := Cascade.ahead _ 255 bnd 419 (863-j) (by omega)
  unfold Cascade.frame at q
  rw [← Ruler.origin (firstRow a b),located]
  rwa [show 255 + ↑(419:Nat) - (863-j) = j-189+↑(0:Nat) by omega] at q

theorem grows (k : Nat) : epoch k < epoch (k+1) := by
  have p : 0 < 2^(span (epoch k)) := Nat.pow_pos (by decide)
  rw [epoch,wait]
  omega

theorem distance {i k : Nat} (le : i ≤ k) : epoch i ≤ epoch k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grows _))

theorem large (k : Nat) : k ≤ epoch k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := grows k; omega

theorem separate {i k : Nat} (lt : i < k) : place k < address i := by
  have a : epoch (i+1) ≤ epoch k := distance lt
  have b := grows i
  unfold place address
  omega

theorem next_snapshot (x : Row) (k : Nat) :
    snapshot x (k+1) = Ruler.frame (snapshot x k) (13*wait (epoch k)) := by
  rw [snapshot,epoch,Nat.mul_add,Ruler.add,snapshot]

theorem map_fetch (x : Row) (k : Nat) :
    fetch (Ruler.frame x (13*wait (epoch k))) (k+1) =
      travel (fetch x k) (wait (epoch k)) := by
  funext i
  unfold fetch travel
  rw [translated_right,epoch]
  congr 1
  omega

theorem read_fetch (x : Row) (k : Nat) : read (fetch x k) 68 = read x (address k) := by
  simp only [read,fetch,address]
  congr 3 <;> omega

theorem emit_fetch (x : Row) (k : Nat) :
    emit (fetch x k) = Ruler.frame x 1 (address k) := by
  unfold fetch emit
  rw [translated_right]
  rfl

theorem edit_fetch (x : Row) (k : Nat) :
    fetch (toggle x (place k)) k = toggle (fetch x k) 70 := by
  funext i
  unfold fetch toggle place address
  split <;> split <;> first | rfl | omega

variable {x : Row}

theorem Blank.future (h : Blank x) (t : Nat) : Blank (Ruler.frame x t) := by
  intro i hi
  have q := Cascade.ahead x 863 (fun j hj => h j (by omega)) t (863-i) (by omega)
  unfold Cascade.frame at q
  rwa [show 863+(t:Int)-(863-i)=i+t by omega] at q

theorem Blank.edit (h : Blank x) (k : Nat) : Blank (toggle x (place k)) := by
  intro i hi
  rw [toggle,if_neg (by unfold place address; omega)]
  exact h i hi

/-- Every cell from the newly sampled gate to positive infinity
returns after this wait. No hypothesis on the left is required. -/
theorem Blank.fixed (h : Blank x) (k : Nat) (i : Int) (hi : address k-900-19*(epoch k:Int) ≤ i) :
    Ruler.frame x (13*wait (epoch k)) i = x i := by
  let p := 2^(span (epoch k))
  have once (j : Nat) : Ruler.frame x (j+p) i = Ruler.frame x j i := by
    have q := Cascade.prefix_period x 863 (fun u hu => h u (by omega))
      (span (epoch k)) j (863-i) (by unfold span; unfold address at hi; omega)
    unfold Cascade.frame at q
    unfold Ruler.frame p
    rwa [show 863+↑(j+2^(span (epoch k)))-(863-i) =
             i+↑(j+2^(span (epoch k))) by omega,
         show 863+(j:Int)-(863-i)=i+j by omega] at q
  have many (n : Nat) : Ruler.frame x (n*p) i = x i := by
    induction n with
    | zero => rw [Nat.zero_mul,Ruler.origin]
    | succ n ih => rw [Nat.succ_mul,once,ih]
  rw [wait,← Nat.mul_assoc]
  exact many _

theorem Blank.preserve (h : Blank x) (k i : Nat) (le : i ≤ k) :
    read (Ruler.frame x (13*wait (epoch k))) (address i) = read x (address i) := by
  have near : address k ≤ address i := by unfold address; have := distance le; omega
  rw [read,read,h.fixed k _ (by omega),h.fixed k _ (by omega),h.fixed k _ (by omega)]

end Rule30.Recurrent.Line
