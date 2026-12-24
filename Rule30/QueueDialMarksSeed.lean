import Rule30.QueueDialGlintResult

/-! The visible symbol is the spacing of the two rightmost high
cells in one current row. The input is a finite phase of the
isolated one. Arbitrary translations have the same symbols. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def base (n : Nat) := frame Pin.single (2^n)
def left (n : Nat) : Int := -2*↑(2^n:Nat)
def code : Encoding where
  left := Beacon.blank
  right := Beacon.blank
  start w := left w.length
  data w := List.ofFn fun i : Fin (2*2^w.length+1) => base w.length (left w.length+↑i.val)

theorem encoded (w : Word) : code.row w=base w.length := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · next g =>
    rw [base,(Pin.west _).2 _ (by unfold left at g;omega)]
    simp [Beacon.blank,Period.read]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  next h =>
    rw [List.length_ofFn] at h
    have g : 0<i := by unfold left at h;omega
    rw [base,Pin.east _ _ (by omega),Pin.single,decide_eq_false (by omega)]
    simp [Beacon.blank,Period.read]

def field (n : Nat) (j : Int) := Anchor.move (base n) j

def pair (x : Row) (t : Nat) (e : Int) (z : Nat) :=
  run x t e=true ∧ (∀i>e,run x t i=false) ∧ 0<z ∧
    run x t (e-↑z)=true ∧ ∀i,e-↑z<i → i<e → run x t i=false

def signal (x : Row) (t z : Nat) := ∃e,pair x t e z

theorem only {x : Row} {t : Nat} {e f : Int} {z y : Nat}
    (a : pair x t e z) (b : pair x t f y) : e=f ∧ z=y := by
  have h : e=f := by
    rcases Int.lt_trichotomy e f with g|g|g
    · have := a.2.1 _ g;rw [b.1] at this;contradiction
    · exact g
    have := b.2.1 _ g;rw [a.1] at this;contradiction
  subst f
  obtain ⟨_,_,l,k,g⟩ := a
  obtain ⟨_,_,m,u,v⟩ := b
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy z y with q|q|q
  · have := v (e-↑z) (by omega) (by omega);rw [k] at this;contradiction
  · exact q
  have := g (e-↑y) (by omega) (by omega);rw [u] at this;contradiction

theorem singleton {x : Row} {t z y : Nat} (a : signal x t z) (b : signal x t y) : z=y := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact (only a b).2

theorem origin : ray 0=1 := by decide +kernel

theorem positive (i : Nat) : ray (i+1)≠1 := by
  have f := Kite.ordered (show 0<i+1 by omega)
  rw [origin] at f;omega

variable (n : Nat) (j : Int)

theorem literal (t : Nat) (i : Int) :
    run (field n j) t (j+↑t+i)=frame Pin.single (2^n+t) i := by
  rw [Ruler.add]
  have e : field n j=Anchor.localRow (base n) (-j) := by
    funext r;rw [field,Anchor.move,Anchor.localRow,Int.sub_eq_add_neg]
  rw [e,Anchor.seen,show j+↑t+i+-j=i+↑t by omega];rfl

theorem found (t r k : Nat) (g : 2^n+t=2^r*(2*k+1)) :
    pair (field n j) t (j+↑t) (ray r) := by
  have f := Cursor.detect Pin.clock r k 0
  rw [Nat.zero_add,Pin.clock.zero,Fast.Clock.row,show Pin.clock.P=1 from rfl,
    Nat.one_mul,Kite.whereAt,←g,show Pin.clock.x=Pin.single from rfl] at f
  have l := Kite.positive r
  refine ⟨?_,?_,l,?_,?_⟩
  · rw [←Int.add_zero (j+↑t),literal,Pin.east _ _ (by omega)];rfl
  · intro i h
    rw [show i=j+↑t+(i-(j+↑t)) by omega,literal,Pin.east _ _ (by omega),
      Pin.single,decide_eq_false (by omega)]
  · rw [Int.sub_eq_add_neg,literal,Bool.eq_not_of_ne f.1]
    simp [Pin.single,show -(ray r : Int)≠0 by omega]
  intro i h a
  rw [show i=j+↑t+(i-(j+↑t)) by omega,literal,f.2 _ (by omega)]
  simp [Pin.single,show i-(j+↑t)≠0 by omega]

theorem raw (t r k : Nat) (g : 2^n+t=2^r*(2*k+1)) (z : Nat) :
    signal (field n j) t z ↔ z=ray r :=
  ⟨fun h => singleton h ⟨_,found n j t r k g⟩,fun h => h.symm ▸ ⟨_,found n j t r k g⟩⟩

theorem loaded (z : Nat) : signal (field n j) 0 z ↔ z=ray n :=
  raw n j 0 n 0 (by simp) z

theorem existsAt (t : Nat) : ∃z,signal (field n j) t z := by
  have := Nat.two_pow_pos n
  obtain ⟨i,k,g⟩ := Ruler.decompose (2^n+t) (by omega)
  exact ⟨_,(raw n j t i k g _).mpr rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
