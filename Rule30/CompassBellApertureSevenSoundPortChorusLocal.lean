import Rule30.CompassBellApertureSevenSoundPortChorusStack

/-!
On *any* row with the indicated ordinary Queue parse, the trigger
reads the real head. If the tape starts at the second bit of three
0110 packets, every site of the prepared western strip is present.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock precision)
open Queue.Flare.Focus (age aged location)
open Pulse (Word)
open ForwardLoom.Glass (Covers)

variable {c d : Clock} {i : Nat} {x : Row} {p : Int}

theorem Ready.signal (h : Ready c i) : c.row (stamp i) (pivot c i)=true := by
  have f := h 29 (by decide)
  rw [show pivot c i-29+↑(29:Nat)=pivot c i by omega] at f
  exact f.symm.trans (by decide)

private theorem oneBit (c : Clock) (i : Nat) (b : Bool) (v : Word) :
    c.row (Queue.launch (address i) (b::v)) (pivot c i)=
      c.row (Queue.launch (address i) [b]) (pivot c i) := by
  rw [address,ForwardLoom.Glass.apart]
  exact c.periodic _ _ _ _ (c.decreasing (by unfold address;omega))

theorem Ready.head (h : Ready c i) (b : Bool) (v : Word) :
    c.row (Queue.launch (address i) (b::v)) (pivot c i)=b := by
  have u := h.signal
  change c.row (Queue.launch (address i) (true::_)) (pivot c i)=true at u
  rw [oneBit] at u
  rw [oneBit]
  cases b
  · have e : Queue.launch (address i) [true]=Queue.launch (address i) [false]+2^(address i+1) := by
      rw [Queue.formula,Queue.formula,Nat.pow_succ]
      change 2^address i*7=2^address i*5+2^address i*2
      omega
    rw [e] at u
    have z : c.row (Queue.launch (address i) [false]+2^(address i+1)) (pivot c i)≠
        c.row (Queue.launch (address i) [false]) (pivot c i) := (c.front _ _).1
    rw [u] at z
    exact Bool.eq_false_iff.mpr (Ne.symm z)
  exact u

theorem Ready.west (h : Ready c i) (v : Word) :
    West (c.row (Queue.launch (address i) (target++v))) (pivot c i) := by
  intro j l
  have g : c.tap (Queue.limit (address i) target)<pivot c i-29 := by
    change c.tap (address i+33)<pivot c i-29
    have z := level c (address i+1) 32
    change c.tap (address i+33)≤pivot c i-↑(32:Nat) at z
    omega
  have u : stock.testBit j=train.testBit j := by
    have a : stock=train%2^29 := by decide
    rw [a,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  rw [Queue.added,Nat.add_comm,c.periodic _ _ _ _ (by omega),u]
  exact h _ (by omega)

structure Local (c : Clock) (i : Nat) : Prop where
  head : ∀ (x : Row) (b : Bool) (v : Word), c.parse x (address i) (b::v)=true →
    x (pivot c i)=b
  west : ∀ (x : Row) (v : Word), c.parse x (address i) (target++v)=true →
    West x (pivot c i)

variable {e : Nat} {v : Word}

private theorem beneath (c : Clock) (i : Nat) (v : Word) :
    c.tap (precision (address i) (target++v))<pivot c i-29 := by
  have z := level c (address i+1) 30
  have g : address i+1+30<precision (address i) (target++v) := by
    unfold precision
    rw [List.length_append,show target.length=11 by rfl]
    omega
  have := c.decreasing g
  unfold pivot
  omega

private theorem extract (g : Covers d (age c e) p) (k : d.parse x (address i) v=true)
    (z : Int) (l : p≤z) (u : z≤c.d) (w : c.tap (precision (address i) v)<z) :
    x z=c.row (Queue.launch (address i) v) z := by
  let t := precision (address i) v
  let a := Queue.launch (address i) v
  have b : d.tap t<z := by
    apply Classical.byContradiction
    intro y
    have a : (age c e).tap t<z := by rw [location];exact w
    have l' : p≤d.tap t := by omega
    have h := (d.change t).1
    rw [g.row _ _ l',g.x _ l'] at h
    exact h (((age c e).change t).2 _ (by omega))
  have h := ((d.band x (d.row (d.offset a t)) t).mp k z b (by rw [g.d];exact u))
  have y : e+d.offset a t=a+2^t*(e+1) := by
    have t' : d.E=e := g.E
    rw [←t']
    exact d.offset_age a t
  rw [h,g.row _ _ l,aged,y,c.periodic _ _ _ _ w]

theorem Ready.localAt (h : Ready c i) (g : Covers d (age c e) p)
    (l : p≤pivot c i-29) : Local d i := by
  have u := bound c i
  have y : pivot (age c e) i=pivot c i := location ..
  have z : pivot d i=pivot c i := (point (i:=i) g (by rw [y];omega)).trans y
  constructor
  · intro x b v k
    rw [z,extract g k _ (by omega) (by omega),h.head]
    exact c.decreasing (by unfold precision;omega)
  intro x v k j b
  have w := beneath c i v
  rw [z,extract g k _ (by omega) (by omega) (by omega)]
  exact h.west v j b

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
