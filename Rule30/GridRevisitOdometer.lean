import Rule30.GridRevisitQuartStation
import Rule30.HiddenSparkMemory
import Rule30.TransitLagWrite

/-!
The 17-tick waiting interval of a live pulse clocks a register of
unbounded precision. Every beat shifts the leading one by 34 rays.
The first differing rays give an unbounded binary register, and
the low three digits have a particularly simple physical layout.
-/
namespace Rule30.Grid.Revisit.Meter
open HiddenTile
open Ruler (frame)
open Buffer (idlePair)
open Threshold (Delay)
open Routing.Op (LeftEq)
open HiddenSpark (Digit)
open Ruler.Tapped.Flow (Digital)

def base : Row := fun i => if i<0 then false else braid (fun _ => false) 0 i
def atBeat (n : Nat) := frame base (17*n)
def leading (n : Nat) : Int := 2-34*↑n

theorem edge (t : Nat) :
    frame base t (2-2*↑t)=true ∧ ∀i : Int, i<2-2*↑t → frame base t i=false := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    refine ⟨by decide,?_⟩
    intro i hi
    rcases show i<0 ∨ i=0 ∨ i=1 by omega with h|rfl|rfl
    · exact if_pos h
    · decide
    decide
  | succ t ih =>
    constructor
    · rw [advance,ih.2 _ (by omega),ih.2 _ (by omega),
        show (2-2*↑(t+1:Nat)+2:Int)=2-2*↑t by omega,ih.1]
      rfl
    intro i hi
    rw [advance,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem front (n : Nat) :
    atBeat n (leading n)=true ∧ ∀i, i<leading n → atBeat n i=false := by
  rw [atBeat,show leading n=2-2*↑(17*n:Nat) by unfold leading;omega] <;> apply edge

theorem distinct {a b : Nat} (l : a<b) : ¬LeftEq (atBeat a) (atBeat b) := by
  intro h
  have g := (front b).1
  rw [←h _ (by unfold leading;omega),(front a).2 _ (by unfold leading;omega)] at g
  contradiction

theorem east (t : Nat) (i : Int) (l : 0≤i) :
    frame base t i=braid (fun _ => false) t i := by
  rw [←idle]
  exact Ruler.same (a:=0) (fun _ h => if_neg (by omega)) t i l

theorem reset (n : Nat) (i : Int) (l : 0≤i) : atBeat n i=base i := by
  rw [atBeat,east _ _ l,←idle,repeats,base,if_neg (by omega)]

theorem pair (t : Nat) : Strip (frame base t) 0 2 (idlePair t) := by
  intro i l
  rw [east _ _ (by omega),braid,lane,idlePair,show ((0+↑i:Int)%26).toNat=i by omega,
    show 4=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem existsDigit (i : Nat) :
    ∃j, j<0 ∧ Digit base (17*2^i) j := by
  have g : atBeat (2^i)≠base := by
    intro h
    have u := distinct (Nat.two_pow_pos i)
    rw [h,show atBeat 0=base by rw [atBeat,Nat.mul_zero,Ruler.origin]] at u
    exact u (fun _ _ => rfl)
  obtain ⟨j,p⟩ := exists_rightmost (r:= -1) g (fun k l => reset _ k (by omega))
  refine ⟨j,?_,⟨p⟩⟩
  exact Int.lt_of_not_ge (fun h => p.1 (reset _ _ h))

noncomputable def tap (i : Nat) := Classical.choose (existsDigit i)
theorem western (i : Nat) : tap i<0 := (Classical.choose_spec (existsDigit i)).1
theorem digit (i : Nat) : Digit base (17*2^i) (tap i) := (Classical.choose_spec (existsDigit i)).2

theorem grows (i : Nat) : tap (i+1)<tap i := by
  apply Int.lt_of_not_ge
  intro l
  have g := (digit i).double 0 _ l
  rw [Nat.zero_add,Ruler.origin,show 17*2^i+17*2^i=17*2^(i+1) by
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]] at g
  exact (digit (i+1)).edge.1 g

noncomputable def bank (n i : Nat) := atBeat n (tap i)
theorem digital : Digital bank := by
  intro i n
  rw [bank,bank,atBeat,atBeat,Nat.mul_add]
  exact (digit i).flip _

variable {x : Row} {d a : Nat}

structure Ready (x : Row) (a d : Nat) : Prop where
  register : LeftEq x (atBeat a)
  pulse : Delay x 0 d

theorem Ready.during (h : Ready x a d) (t : Nat) (b : t≤17*d) :
    LeftEq (frame x t) (frame base (17*a+t)) := by
  induction t with
  | zero =>
    rw [Ruler.origin,Nat.add_zero]
    exact h.register
  | succ t ih =>
    have e (j : Int) (l : j<2) : frame x t j=frame base (17*a+t) j := by
      by_cases q : j<0
      · exact ih (by omega) j q
      have g := h.pulse.1 t b j.toNat (by omega)
      have p := pair (17*a+t) j.toNat (by omega)
      rw [show (0:Int)+↑j.toNat=j by omega] at g p
      unfold idlePair clock at g p
      rw [g,p,show (17*a+t)%17=t%17 by omega]
    intro i hi
    rw [←Nat.add_assoc,advance,advance,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem Ready.beat (h : Ready x a d) {n : Nat} (l : n≤d) :
    LeftEq (frame x (17*n)) (atBeat (a+n)) := by
  rw [atBeat,Nat.mul_add]
  exact h.during _ (by omega)

theorem Ready.contact (h : Ready x a d) :
    LeftEq (frame x (17*d)) (atBeat (a+d)) ∧ Pace.seam.On (frame x (17*d)) 0 :=
  ⟨h.beat (Nat.le_refl _),h.pulse.2⟩

theorem Ready.words (h : Ready x a d) (m : Nat) (w : Nat → Bool) (b : 2^m≤d) :
    ∃n, n<2^m ∧ ∀i, i<m → frame x (17*n) (tap i)=w i := by
  have c : Digital (fun n i => bank (a+n) i) := by
    intro i n
    dsimp only
    rw [←Nat.add_assoc]
    exact digital i (a+n)
  obtain ⟨n,l,p⟩ := Transit.Lag.assign c m w
  refine ⟨n,l,fun i u => ?_⟩
  rw [h.beat (by omega : n≤d) _ (western i)]
  simpa using p 0 i u

end Rule30.Grid.Revisit.Meter
