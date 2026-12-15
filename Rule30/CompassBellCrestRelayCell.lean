import Rule30.CompassQueueFlareRelay
import Rule30.Quad.GliderCone

/-!
A two-cell comparison in an otherwise intact period of the Flare
background. An unmodified period passes traffic from farther up.
Either discrepancy, or both together, make the same first low on
tick 22. No assumption is made on the cells past this light cone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Center.Reverse (word)

def field (b c : Bool) (j : Int) :=
  if j=12 then b else if j=13 then c else bit (47+j)

def Cell (x : Row) (a : Int) (b c : Bool) :=
  ∀ i<a+26, x i=field b c (i-a)

private def packed (b c : Bool) : Nat :=
  0xdef11e0e6e65 + 2^34*b.toNat + 2^35*c.toNat

private def sample (b c : Bool) (t i : Nat) :=
  (Packet.evolve (packed b c) t).testBit (22+i-t)

variable {x : Row} {a : Int} {b c : Bool}

theorem ordinary (j : Int) : field false true j=bit (47+j) := by
  rw [field]
  split;· subst j;decide
  split;· subst j;decide
  rfl

theorem Cell.base (h : Cell x a b c) : Base x a 47 := by
  intro i hi
  rw [h _ (by omega),field,if_neg (by omega),if_neg (by omega)]

private theorem Cell.bits (h : Cell x a b c) (t i : Nat) (u : t≤22) (v : i<4) :
    run x t (a+↑i)=sample b c t i := by
  have p : ∀ b c : Bool, ∀ j : Fin 48,
      (packed b c).testBit j.val=field b c (-22+↑j.val) := by decide +kernel
  have y : Packet.Has x (a-22) 48 (packed b c) := by
    intro j hj
    rw [h _ (by omega),show a-22+↑j-a= -22+↑j by omega]
    exact p b c ⟨j,hj⟩
  have q := Quad.Glider.after (m:=48-2*t) y t (by omega) (22+i-t) (by omega)
  rw [Ruler.frame,show a-22+↑(22+i-t:Nat)+↑t=a+↑i by omega] at q
  exact q.symm

private def four (b c : Bool) (t : Nat) :=
  let f (i : Nat) := (sample b c t i).toNat
  f 0+2*(f 1+2*(f 2+2*f 3))

private theorem Cell.read (h : Cell x a b c) (t : Nat) (u : t≤22) :
    word (run x t) a 4=four b c t := by
  have r (i : Nat) (l : i<4) := h.bits t i u l
  rw [word,word,word,word,word,
    show run x t a=sample b c t 0 by simpa using r 0 (by decide),
    show run x t (a+1)=sample b c t 1 from r 1 (by decide),
    show a+1+1=a+↑(2:Nat) by omega,r 2 (by decide),
    show a+↑(2:Nat)+1=a+↑(3:Nat) by omega,r 3 (by decide),four]
  simp

theorem Cell.armed (h : Cell x a b c) : Armed x a := by
  refine ⟨h.base,?_⟩
  exact (h.read 0 (by decide)).trans (by cases b <;> cases c <;> decide +kernel)

theorem Cell.result (h : Cell x a b c) :
    word (run x 11) a 4=8 ∧ run x 21 (a+3)=true ∧
    word (run x 22) a 4=(if b || !c then 0 else 8) := by
  rw [h.read 11 (by decide),h.read 22 (by decide),
    show (3:Int)=↑(3:Nat) by rfl,h.bits _ _ (by decide) (by decide)]
  cases b <;> cases c <;> decide +kernel

theorem Cell.onset (h : Cell x a b c) (e : (b || !c)=true) : onset x a 2 := by
  refine ⟨?_,?_⟩
  · change word (run x 22) a 4≠8
    rw [h.result.2.2,e];decide
  intro j l f
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact f h.armed.2
  exact f h.result.1

theorem Cell.report {n : Nat} (h : Cell x (site (11*n)) b c) (e : (b || !c)=true) :
    first x (40+286*n) := by
  rw [show 40+286*n=11*2+flightTime (11*n) by unfold flightTime;omega]
  exact h.armed.report (h.onset e)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
