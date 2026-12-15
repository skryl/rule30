import Rule30.CompassQueueFlareDock

/-! At a fixed station and address there are just two whole
arrival rows for the translated Focus construction. This also
quantifies how much information is lost in the physical row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
open Fast (Clock)
open Pulse (Word)
open Focus (age sense station facing)

def flag (w : Word) := decide (w.head?=some true)
def index (j : Nat) (b : Bool) := 2^j+(if b then 2^(j+1) else 0)

variable (q : Clock) (j N : Nat)

def packet (b : Bool) : Row := fun i =>
  if i<Key.tap N then Key.stencil N (sense q j) i
  else q.row (index j b) (q.tap (j+1)+(i-Key.tap N))

theorem value (b : Bool) :
    packet q j N b (Key.tap N)=sense q j ↔ b=true := by
  have e := Bool.eq_not_of_ne (q.front (2^j) (j+1)).1
  cases b <;> simp [packet,index,sense,e]

theorem change : Copy.flip (packet q j N false) (Key.tap N)=packet q j N true := by
  funext i
  rw [Copy.flip]
  rcases Int.lt_trichotomy i (Key.tap N) with l|rfl|l
  · rw [if_neg (by omega),packet,packet,if_pos l,if_pos l]
  · simp [packet,index,Bool.eq_not_of_ne (q.front (2^j) (j+1)).1]
  rw [if_neg (by omega)]
  simp only [packet,if_neg (by omega : ¬i<Key.tap N),index,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero]
  exact ((q.front (2^j) (j+1)).2 _ (by omega)).symm

theorem lower {x : Row} (h : Key.Open x N (sense q j)) (i : Int) (l : i<Key.tap N) :
    x i=Key.stencil N (sense q j) i := by
  rw [Key.stencil]
  split
  · exact Key.base h _ (by omega)
  rw [←h.2,Center.word_bit _ _ (by unfold Key.tap at l;omega),
    show Key.address N+↑(i-Key.address N).toNat=i by omega]

theorem upper (w : Word) (i : Int) (l : q.tap (j+1)≤i) :
    q.row (launch j w) i=q.row (index j (flag w)) i := by
  have a : index j (flag w)=launch j w%2^(j+2) := by
    simp [index,flag,Key.digits]
  rw [a]
  have z := q.periodic (launch j w%2^(j+2)) (j+2) (launch j w/2^(j+2)) i
    (Int.lt_of_lt_of_le (q.decrease (j+1)) l)
  rw [Nat.mod_add_div] at z
  exact z

variable (e n l : Nat)

theorem opening :
    Key.Open (run (extra (facing q e n j) l) (q.P*n)) (station (q.P*n)+l) (sense q j) := by
  rw [extra,ordinary]
  have a := Focus.opening (age q e) n j
  rw [Focus.polarity] at a
  exact opened _ a l

theorem entire (w : Word) (h : e+n=launch j w) :
    run (extra (facing q e n j) l) (q.P*n)=packet q j (station (q.P*n)+l) (flag w) := by
  funext i
  rw [packet]
  split
  · exact lower q j _ (opening ..) _ (by assumption)
  have a : Key.tap (station (q.P*n)+l)=Key.tap (station (q.P*n))+offset l := by
    unfold Key.tap Key.address Flare.gate offset
    omega
  rw [extra,ordinary,east,Focus.view _ _ _ _ _ (by omega),h,a,
    show i-offset l-Key.tap (station (q.P*n))=i-(Key.tap (station (q.P*n))+offset l) by omega,
    upper _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
