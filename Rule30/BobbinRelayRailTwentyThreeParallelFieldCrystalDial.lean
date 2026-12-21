import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitPinWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An arbitrary periodic trit input beginning with 2 drives a dyadic
register on initially blank stock. The first changed ray after any
power-of-two number of pulses is a physical pin. Unlike an isolated
one seed, here the same right boundary keeps injecting new pulses.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

structure Source where
  word : Trace
  start : ∃ u : Trace, word=u++[hot]

def quick : Source := ⟨history,by exact ⟨history.take 11,rfl⟩⟩
def slow : Source := ⟨pulse48.reverse,by exact ⟨pulse48.reverse.take 47,rfl⟩⟩

def Tip (x : Tape) (n : Nat) := x n=true ∧ ∀i,n<i → x i=false

theorem tipFill (q : Carry) (h : Tip x n) : Tip (fill q x) (n+2) := by
  constructor
  · rw [fill,push,h.1,h.2 _ (by omega)]
    simp
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
  rw [Nat.add_comm,fill,push,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem launch : Tip (fill hot empty) 1 := by
  refine ⟨rfl,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
  rw [Nat.add_comm,fill,push]
  rfl

theorem tipMany (t : Trace) (h : Tip x n) : Tip (fillTrace t x) (n+2*t.length) := by
  induction t with
  | nil => exact h
  | cons q t ih =>
    rw [fillTrace,List.length_cons,show n+2*(t.length+1)=n+2*t.length+2 by omega]
    exact tipFill _ ih

def route (p : Source) (i : Nat) := Twin.train p.word [] i
def applyAt (p : Source) (i : Nat) (s : Tape) := fillTrace (route p i) s
def cell (p : Source) (i : Nat) := applyAt p i empty

theorem shift (p : Source) (i j : Nat) (s : Tape) :
    applyAt p (i+j) s=applyAt p i (applyAt p j s) := by
  rw [applyAt,applyAt,applyAt,route,route,route,append_train,fill_append]

theorem add (p : Source) (i j : Nat) : cell p (i+j)=applyAt p i (cell p j) := shift p i j empty

theorem front (p : Source) {i : Nat} (h : 0<i) :
    Tip (cell p i) (2*(p.word.length*i)-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤i by omega)
  obtain ⟨t,u⟩ := p.start
  rw [Nat.add_comm 1 i,add,cell,applyAt,applyAt,route,route,Twin.train,Twin.train,
    List.append_nil,u,fill_append,fillTrace,fillTrace]
  have g := tipMany (Twin.train (t++[hot]) [] i) (tipMany t launch)
  rw [train_len,List.length_nil,Nat.add_zero,List.length_append] at g
  rw [List.length_append,Nat.mul_succ]
  simp only [List.length_cons,List.length_nil] at g ⊢
  rw [show 2*((t.length+(0+1))*i+(t.length+(0+1)))-1=1+2*t.length+2*((t.length+(0+1))*i) by omega]
  exact g

def first (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => let d := first x n
           if x d then d else n+1

theorem before (x : Tape) (d : Nat) :
    first x d≤d ∧ (∀i<first x d,x i=false) ∧
    (x (first x d)=false → ∀i≤d,x i=false) := by
  induction d with
  | zero =>
    rw [first]
    exact ⟨Nat.le_refl 0,by omega,fun e i l=> by rwa [show i=0 by omega]⟩
  | succ d ih =>
    rw [first]
    by_cases h : x (first x d)=true
    · simp only [h,if_true]
      exact ⟨by omega,ih.2.1,by simp⟩
    have g : x (first x d)=false := Bool.eq_false_iff.mpr h
    simp only [g,Bool.false_eq_true,if_false]
    refine ⟨Nat.le_refl _,fun i l => ih.2.2 g _ (by omega),?_⟩
    intro e i l
    by_cases a : i=d+1
    · rwa [a]
    exact ih.2.2 g _ (by omega)

def edge (p : Source) (k : Nat) := 2*(p.word.length*2^k)-1
def pin (p : Source) (k : Nat) := first (cell p (2^k)) (edge p k)
theorem bound (p : Source) (k : Nat) : pin p k≤edge p k := (before _ _).1
theorem high (p : Source) (k : Nat) : cell p (2^k) (pin p k)=true := by
  by_cases e : cell p (2^k) (pin p k)=true
  · exact e
  have a := (before _ _).2.2 (Bool.eq_false_iff.mpr e) _ (Nat.le_refl _)
  have b := (front p (show 0<2^k from Nat.pow_pos (by decide))).1
  exact False.elim (Bool.noConfusion (a.symm.trans b))

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
