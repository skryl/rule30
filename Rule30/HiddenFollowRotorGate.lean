import Rule30.HiddenFollowRotorGateCheck

/-!
The same A ray that cycles on a quiet board also accepts a physical
write when a pulse reaches the rotor. The write combines its value
at a regular contact with an internal bit three ticks later. The
operands can be tested independently on the very rows that use them.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Gate
open HiddenTile
open HiddenTile.Relay (put play evolve)
open Fir (view)
open TagRelay.Sixteen
open Ruler (frame)
open Bridge (Arrival)

def Ready (x : Row) (j : Int) (n p q : Nat) :=
  Strip x j n q ∧ Tap.Supply x j p

abbrev Input (x : Row) (j : Int) := Ready x j 1601 430 column

def first (x : Row) (j : Int) (a : Bool) := put x (j+1539) a
def later (x : Row) (j : Int) (a : Bool) := run (first x j a) 3
def trial (x : Row) (j : Int) (a b : Bool) :=
  run (put (later x j a) (j+1543) b) 1

variable {x : Row} {j : Int} {n p q t : Nat}

set_option maxRecDepth 8192
set_option exponentiation.threshold 2400

theorem translate {v : List Bool} (c : Cold (frame x t) j p v) :
    Cold (run x t) (j+↑t) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at c ⊢
    rw [show j+↑t-↑(span b)=j-↑(span b)+↑t by omega]
    refine ⟨?_,ih c.2⟩
    intro k l
    rw [←c.1 k l,frame,show j-↑(span b)+↑t+↑k=j-↑(span b)+↑k+↑t by omega]

theorem Ready.physical (h : Ready (frame x t) j n p q) :
    Ready (run x t) (j+↑t) n p q := by
  refine ⟨?_,fun k => translate (h.2 k)⟩
  intro i l
  rw [←h.1 i l,frame,show j+↑t+↑i=j+↑i+↑t by omega]

theorem Ready.edit (h : Ready x j n p q) (i : Nat) (d : Bool) :
    Ready (put x (j+↑i) d) j n p (Cascade.change q i d) := by
  refine ⟨Cascade.edit h.1 i d,fun k => (h.2 k).congr ?_⟩
  intro r l
  rw [put,if_neg (by omega)]

theorem Ready.roll (h : Ready x j n p q) (l : 2*t≤n)
    (c : ∀i : Fin t,eff (play q i.val)=pair (p+i.val)) :
    Ready (run x t) (j+↑t) (n-2*t) (p+t) (play q t) := by
  apply Ready.physical
  refine ⟨evolve h.1 _,h.2.wait ?_ rfl⟩
  intro r k
  exact ⟨play q r,fun i v => (evolve h.1 r) i (by omega),c ⟨r,k⟩⟩

theorem before (h : Input x j) (a : Bool) :
    Ready (later x j a) (j+3) 1595 433 (play (pre a) 3) :=
  (h.edit 1539 a).roll (t:=3) (by decide) (by cases a <;> decide +kernel)

theorem after (h : Input x j) (a b : Bool) :
    Ready (trial x j a b) (j+4) 1593 434 (post a b) := by
  have z := ((before h a).edit 1540 b).roll (t:=1) (by decide)
    (by cases a <;> cases b <;> decide +kernel)
  rw [show j+3+↑(1540:Nat)=j+1543 by omega,show j+3+↑(1:Nat)=j+4 by omega] at z
  exact z

def pins (x : Row) (j : Int) (a u b s : Bool) :=
  x j=a ∧ x (j+1)=u ∧ x (j+2)=b ∧ x (j+3)=s

private theorem pins_of {i : Nat} {a d b s : Bool} (h : Strip x j n q) (l : i+4≤n)
    (v : q.testBit i=a ∧ q.testBit (i+1)=d ∧ q.testBit (i+2)=b ∧ q.testBit (i+3)=s) :
    pins x (j+↑i) a d b s := by
  rw [pins,h i (by omega),show j+↑i+1=j+↑(i+1) by omega,h _ (by omega),
    show j+↑i+2=j+↑(i+2) by omega,h _ (by omega),
    show j+↑i+3=j+↑(i+3) by omega,h _ (by omega)]
  exact v

theorem contact (h : Input x j) : pins x (j+1539) true false false false :=
  pins_of (i:=1539) h.1 (by decide) (by decide +kernel)

theorem line (h : Input x j) (a : Bool) :
    pins (run (first x j a) 2) (j+1541) a false false false ∧
    pins (later x j a) (j+1542) a false false true := by
  have v := (h.edit 1539 a).roll (t:=2) (by decide) (by cases a <;> decide +kernel)
  rw [show j+1541=j+↑(2:Nat)+↑(1539:Nat) by omega,show j+1542=j+3+↑(1539:Nat) by omega]
  exact ⟨pins_of v.1 (by decide) (by cases a <;> decide +kernel),
    pins_of (before h a).1 (by decide) (by cases a <;> decide +kernel)⟩

theorem written (h : Input x j) (a b : Bool) : trial x j a b (j+1543)=(a ^^ b) := by
  rw [show j+1543=j+4+↑(1539:Nat) by omega,(after h a b).1 1539 (by decide)]
  exact (gate a b).1

theorem unchanged (h : Input x j) : trial x j true false=run x 4 := by
  have k : first x j true=x := by
    funext i
    rw [first,put]
    split
    · subst i;exact (contact h).1.symm
    rfl
  have e := (line h true).2.2.1
  have z : put (later x j true) (j+1543) false=later x j true := by
    funext i
    rw [put]
    split
    · subst i;rw [show j+1543=j+1542+1 by omega,e]
    rfl
  rw [trial,z,later,k,←run_add]

theorem exit (h : Input x j) (a b : Bool) :
    Arrival (trial x j a b) (j+4) 434 (state (a ^^ b)) (delay (a ^^ b)) := by
  have r := (after h a b).1
  have u : Packet.Has (view (trial x j a b) (j+4)) 0 1593 (post a b) := by
    intro k l
    rw [view,Int.zero_add]
    exact (r k l).symm
  obtain ⟨g,z⟩ := (Ending.begin u).advance (gate a b).2.2
  rw [Tap.plane] at g
  refine ⟨?_,?_,by cases a <;> cases b <;> decide⟩
  · intro t l
    refine ⟨Packet.evolve (post a b) t,?_,cleared (gate a b).2.1 l⟩
    intro k v
    have w := z t l k v
    rw [Tap.plane] at w
    exact w
  intro k l
  have w := g k l
  rw [Int.zero_add] at w
  exact w.symm

end Rule30.HiddenFollow.Phase.Rotor.Gate
