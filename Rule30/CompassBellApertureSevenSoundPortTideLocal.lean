import Rule30.CompassBellApertureSevenSoundPortTideStack

/-!
At each aperture the incident value is the true Queue head.
Both the bright and quiet trials use the same six guards, panel
sites and auxiliary clock, in the ordinary stationary frame.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare.Focus (age aged location)
open Pulse (Word)
open ForwardLoom.Glass (Covers)
open Ruler (frame)

variable {c d : Clock} {i n : Nat} {x : Row} {p q : Int} {b : Bool}

def Prepared (x : Row) (q : Int) (b : Bool) :=
  x q=b ∧ ∀k<135,side k=b → run x (delay k) (q-↑k+↑(delay k))=color k

theorem result (h : Prepared x q b) : Outcome x q b := by
  cases b
  · change Low x q
    refine ⟨?_,h.1,?_,?_⟩
    · intro j l
      let k := 68-j
      have a := h.2 k (by unfold k;omega) (by rw [side,decide_eq_false (by unfold k;omega)])
      have y : delay k=39 := by
        rw [delay,if_neg (by unfold k;omega),if_pos (by unfold k;omega)]
      rw [y,show q-↑k+↑(39:Nat)=q-29+↑j by unfold k;omega,color,
        if_neg (by unfold k;omega),if_pos (by unfold k;omega),show 68-k=j by unfold k;omega] at a
      exact a.symm
    · have a := h.2 39 (by decide) (by decide)
      rw [show delay 39=39 by decide,show q-↑(39:Nat)+↑(39:Nat)=q by omega] at a
      exact a.trans (by decide)
    intro u l t
    have a := h.2 (69+u) (by omega) (by rw [side,decide_eq_false (by omega)])
    rw [show delay (69+u)=u by rw [delay,if_neg (by omega),if_neg (by omega)];omega,
      show q-↑(69+u:Nat)+↑u=q-69 by omega,color,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),show 69+u-69=u by omega] at a
    exact a
  change High x q
  refine ⟨?_,h.1,?_⟩
  · intro j l
    have a := h.2 (29-j) (by omega) (by rw [side,decide_eq_true (by omega)])
    rw [show delay (29-j)=0 by rw [delay,if_pos (by omega)],
      show q-↑(29-j:Nat)+↑(0:Nat)=q-29+↑j by omega,color,if_pos (by omega),
      show 29-(29-j)=j by omega] at a
    have d : Chorus.stock.testBit j=Chorus.train.testBit j := by
      have e : Chorus.stock=Chorus.train%2^29 := by decide
      rw [e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact d.trans a.symm
  intro u l
  have a := h.2 (69+u) (by omega) (by rw [side,decide_eq_true (by omega)])
  rw [show delay (69+u)=u by rw [delay,if_neg (by omega),if_neg (by omega)];omega,
    show q-↑(69+u:Nat)+↑u=q-69 by omega,color,if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show 69+u-69=u by omega] at a
  exact a

theorem Ready.head (h : Ready c i) (b : Bool) :
    c.row (stamp i b) (pivot c i)=b := by
  have d := h 0 (by decide)
  rw [wait,show side 0=true by decide,show delay 0=0 by decide,Nat.add_zero,Int.natCast_zero,Int.sub_zero,
    show color 0=true by decide] at d
  have f (a : Bool) : c.row (stamp i a) (pivot c i)=
      c.row (Queue.launch (address i) [a]) (pivot c i) := by
    rw [stamp,show header a=a::(header a).tail by cases a <;> rfl,address,ForwardLoom.Glass.apart]
    exact c.periodic _ _ _ _ (c.decreasing (by unfold address;omega))
  have u : c.row (stamp i true) (pivot c i)=true := d
  rw [f] at u
  rw [f]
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

def spot (c : Clock) (i n : Nat) := pivot c i+↑(c.P*n : Nat)

def Local (c : Clock) (i : Nat) :=
  ∀(n : Nat) (b : Bool) (v : Word), c.E+n=Queue.launch (address i) (header b++v) →
    Outcome (run c.x (c.P*n)) (spot c i n) b

theorem Ready.localAt {e : Nat} (h : Ready c i) (g : Covers d (age c e) p)
    (l : p≤pivot c i-134) : Local d i := by
  intro n b v z
  have f : pivot d i=pivot c i := by
    have r : pivot (age c e) i=pivot c i := location ..
    exact (point (i:=i) g (by rw [r];omega)).trans r
  have u : c.tap (Queue.limit (address i) (header b))<pivot c i-134 := by
    have a := level c (address i+1) 135
    have t : address i+1+135<Queue.limit (address i) (header b) := by
      have r : 46≤(header b).length := by cases b <;> decide
      unfold Queue.limit;omega
    have := c.decreasing t
    unfold pivot;omega
  have r : ∀j≥pivot c i-134,d.row n j=c.row (stamp i b) j := by
    intro j a
    rw [g.row _ _ (by omega),aged,←show d.E=e from g.E,z,Queue.added,
      Nat.add_comm,c.periodic _ _ _ _ (by omega)]
    rfl
  apply result
  constructor
  · change d.row n (pivot d i)=b
    rw [f,r _ (by omega),h.head]
  intro k a y
  have t := Ruler.same r (delay k) (pivot c i-↑k) (by omega)
  rw [Clock.row,Clock.row,←Ruler.add,←Ruler.add] at t
  have w := h k a
  rw [wait,y] at w
  rw [←run_add,spot,f,
    show pivot c i+↑(d.P*n:Nat)-↑k+↑(delay k)=pivot c i-↑k+↑(d.P*n+delay k:Nat) by omega]
  exact t.trans w

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
