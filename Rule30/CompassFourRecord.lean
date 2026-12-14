import Rule30.CompassFourViews

/-!
A width-w record on the actual returning controller. Its w literal
bits may be chosen independently. Any tape beyond the record is
allowed. Subsequent rounds preserve the meaning of the whole
record, including its serial readout and its emptiness test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler
open Arithmetic (Tape)

def Record (x : Row) (i w n : Nat) := ∀ j>ray (i+w), x j=group i n j

/-- Only the ray interval strictly above the next address is loaded. -/
def store (v : View) (i w : Nat) (data : Tape) (tail : Row) : Row := fun j =>
  if ray (i+w)<j then group i (v.compile i data w) j else tail j

def collect (x : Row) (i t : Nat) : Tape := fun k =>
  run x (t+distance (i+k)) t

def unpack (i w : Nat) (samples : Tape) := parallel.signal i (serial.compile i samples w)

variable {x : Row} {i w n : Nat}

theorem store.record (v : View) (i w : Nat) (data : Tape) (tail : Row) :
    Record (store v i w data tail) i w (v.compile i data w) :=
  fun _ h => if_pos h

theorem Record.ready (h : Record x i w n) : Ready x Counter.key start := by
  intro j
  have g := distant (i+w)
  rw [h j (by omega)]
  exact group.ready i n j

theorem Record.east (h : Record x i w n) : East x := by
  intro j hj
  have g := h.ready j.toNat
  rw [layout.blank _ _ _ (by omega),Int.toNat_of_nonneg (by omega)] at g
  exact g

theorem Record.after (h : Record x i w n) (m : Nat) :
    Record (frame x (interval i*m)) i w (n+m) := by
  intro j hj
  rw [← group.add]
  exact same (a:=ray (i+w)+1) (fun p hp => h _ (by omega)) _ _ (by omega)

theorem Record.trim (h : Record x i w n) {k : Nat} (hk : k≤w) :
    Record x i k n := by
  by_cases e : k=w
  · rwa [e]
  have g : ray (i+w)<ray (i+k) := falling (by omega)
  exact fun _ l => h _ (by omega)

theorem Record.equal (h : Record x i w n) (v : View) {k : Nat} (hk : k<w) :
    v.word i x k=v.signal i n k := by
  apply v.same
  have g : ray (i+w)<ray (i+k) := falling (by omega)
  exact fun _ l => h _ (by omega)

theorem Record.phase (h : Record x i w n) (v : View) :
    v.compile i (v.word i x) w=n%2^w :=
  v.recover _ _ _ _ fun _ hj => (h.equal v hj).symm

theorem store.realizes (v : View) (i w : Nat) (data : Tape) (tail : Row)
    (k : Nat) (hk : k<w) : v.word i (store v i w data tail) k=data k :=
  ((store.record v i w data tail).equal v hk).trans (v.realizes i data w k hk)

theorem store.literal (i w : Nat) (data : Tape) (tail : Row) (k : Nat) (hk : k<w) :
    store parallel i w data tail (ray (i+k))=data k :=
  store.realizes parallel _ _ _ _ _ hk

theorem store.left (v : View) (i w : Nat) (data : Tape) (tail : Row) (j : Int)
    (h : j≤ray (i+w)) : store v i w data tail j=tail j :=
  if_neg (by omega)

theorem store.finite (v : View) (i w : Nat) (data : Tape) :
    let z := store v i w data base
    East z ∧ West z (-1-155*(distance (i+w):Int)) := by
  dsimp only
  refine ⟨(store.record v i w data base).east,?_⟩
  intro k
  have a := distance.arrival (i+w)
  rw [store.left _ _ _ _ _ _ (by omega),
    show (-1:Int)-155*(distance (i+w):Int)-k= -1-↑(k+155*distance (i+w):Nat) by omega,
    base.west,← tape.bit,← tape.bit]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [tape,List.length_ofFn,Nat.add_mul_mod_self_left]

/-- During each transaction the physical site is constant. -/
theorem collect.eq (x : Row) (i t : Nat) : collect x i t=serial.word i (frame x t) := by
  funext k
  have e := congrFun (add x t (distance (i+k))) (ray (i+k))
  rw [frame,frame,show ray (i+k)+↑(t+distance (i+k):Nat)=↑t by
    have := distance.arrival (i+k);omega,distance.arrival] at e
  exact e

theorem Record.serial (h : Record x i w n) (m : Nat) :
    Scan.serial.compile i (collect x i (interval i*m)) w=(n+m)%2^w := by
  rw [collect.eq]
  exact (h.after m).phase _

theorem Record.read (h : Record x i w n) (m k : Nat) (hk : k<w) :
    unpack i w (collect x i (interval i*m)) k=
      frame x (interval i*m) (ray (i+k)) := by
  rw [unpack,h.serial m,← parallel.periodic i (n+m) w k hk]
  exact ((h.after m).equal parallel hk).symm

/-- Every bit can be recovered at launch from a single column,
with the suffix left completely unspecified. -/
theorem store.read (i w : Nat) (data : Tape) (tail : Row) (k : Nat) (hk : k<w) :
    unpack i w (collect (store parallel i w data tail) i 0) k=data k := by
  have a := (store.record parallel i w data tail).read 0 k hk
  rw [Nat.mul_zero,origin,store.literal _ _ _ _ _ hk] at a
  exact a

theorem collect.deadline (i w k : Nat) (hk : k<w) :
    distance (i+k)<interval (i+w) := by
  have a := (distance.bounds (i+k)).2
  have b : 12<interval (i+k) := by
    have p := Nat.two_pow_pos (i+k)
    unfold interval;omega
  have c : interval (i+k+1)≤interval (i+w) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [scaled,show 2^1=2 by decide] at c
  omega

theorem Record.restore (h : Record x i w n) (m : Nat) :
    ∀ j>ray (i+w), frame x (interval (i+w)*m) j=x j := by
  rw [scaled,Nat.mul_assoc]
  intro j hj
  rw [h.after (2^w*m) _ hj,h _ hj,preserve i n w m j hj]

/-- The same finite test recognizes the all-reference prefix on
every record. Its only additional parameter is the cutoff depth. -/
theorem Record.clear (h : Record x i w n) (deep : 10<distance (i+w)) :
    (∀ t≤distance (i+w)-11, Screen.valid (run x t)) ↔ n%2^w=0 := by
  rw [Screen.through h.ready]
  have a := distance.arrival (i+w)
  constructor
  · intro g
    have eq : ∀ k<w, parallel.signal i n k=parallel.signal i 0 k := by
      intro k hk
      have lt : ray (i+w)<ray (i+k) := falling (by omega)
      change group i n (ray (i+k))=group i 0 _
      rw [← h _ lt,g _ (by omega),group.zero]
    rw [parallel.unique i w n 0 eq,Nat.zero_mod]
  intro e j hj
  have b := preserve i 0 w (n/2^w) j (by omega)
  rw [Nat.zero_add,show 2^w*(n/2^w)=n by have := Nat.mod_add_div n (2^w);omega,
    group.zero] at b
  exact (h j (by omega)).trans b

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
