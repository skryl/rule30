import Rule30.GridDelayOrderCarry

/-!
A 68-tick clock just below a 34-tick input converts arrival time
to an actual cell. The first six waiting cells implement a half
adder with an independent operand. The active edge supplies the
second operand, and the next seven ticks supply the sum and carry.
-/
namespace Rule30.Grid.DelayWord.Adder
open ForwardLoom ForwardLoom.Weave
open HiddenTile (Strip tick)
open Ruler (frame)

def idle (u : Bool) : Nat → Nat
  | 0 => if u then 1 else 3
  | t+1 => tick (64*pair t+idle u t)%64

def field (u : Bool) (p : Nat) := idle u (p%68)
def literal (u : Bool) := if u then 39 else 36
def inputs (u b : Bool) : Nat := 41+2*(!u).toNat+4*b.toNat

theorem first (u : Bool) : field u 17=literal u := by cases u <;> decide +kernel

theorem advance (u : Bool) (p : Nat) :
    field u p<2^6 ∧ tick (2^6*pair p+field u p)%2^6=field u (p+1) := by
  have c : ∀ i : Fin 68, field u i.val<2^6 ∧
      tick (2^6*pair i.val+field u i.val)%2^6=field u (i.val+1) := by
    cases u <;> decide +kernel
  have a := c ⟨p%68,by omega⟩
  dsimp only [field,pair] at a ⊢
  rw [Nat.mod_mod,show p%68%34=p%34 by omega,
    show (p%68+1)%68=(p+1)%68 by omega] at a
  exact a

def Contact (x : Row) (r : Int) (t : Nat) :=
  (∀ i<t, Strip (frame x i) r 2 (pair (17+i))) ∧ pulse (frame x t) r false

def place (x : Row) (r : Int) (u : Bool) : Row := fun i =>
  if r-6≤i ∧ i<r then (literal u).testBit (i-(r-6)).toNat else x i

theorem outside (x : Row) (r : Int) (u : Bool) (i : Int) (h : i<r-6 ∨ r≤i) :
    place x r u i=x i := by rw [place,if_neg (by omega)]

theorem contact {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (u : Bool) :
    Contact (place x r u) r t := by
  have a (i : Nat) (j : Int) (l : r≤j) :
      frame (place x r u) i j=frame x i j :=
    Ruler.same (fun k z => outside x r u k (.inr z)) _ j l
  constructor
  · intro i l j b
    rw [a _ _ (by omega)]
    exact h.1 i l j b
  intro i l
  rw [a _ _ (by omega)]
  exact h.2 i l

theorem waiting {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (u : Bool)
    (v : Nat) (l : v≤t) :
    Strip (frame (place x r u) v) (r-6) 6 (field u (17+v)) := by
  induction v with
  | zero =>
    rw [Ruler.origin,Nat.add_zero,first]
    intro i b
    rw [place,if_pos (by omega),show (r-6+↑i-(r-6)).toNat=i by omega]
  | succ v ih =>
    have a := HiddenTile.Pace.join (l:=6) (ih (by omega))
      ((contact h u).1 v (by omega)) (advance u (17+v)).1
    rw [←Nat.add_assoc]
    exact a.next.trim (by decide) (advance u (17+v)).2

theorem present {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (u b : Bool)
    (e : t%68=19+34*b.toNat) :
    Strip (frame (place x r u) t) (r-6) 6 (inputs u b) := by
  have a := waiting h u t (Nat.le_refl _)
  have z : field u (17+t)=inputs u b := by
    unfold field
    rw [show (17+t)%68=(17+(19+34*b.toNat))%68 by omega]
    cases u <;> cases b <;> decide +kernel
  rwa [z] at a

def Output (y : Row) (r : Int) (u b : Bool) :=
  y (r-6)=(u && b) ∧ y (r-5)=(u ^^ b) ∧ y (r-4)=(!b)

theorem evaluate {y : Row} {r : Int} {u b : Bool}
    (a : Strip y (r-6) 6 (inputs u b)) (p : pulse y r false) :
    Output (frame y 7) r u b := by
  have z := HiddenTile.Pace.join (l:=6) a p
    (show inputs u b<2^6 by cases u <;> cases b <;> decide)
  rw [←Ruler.origin y] at z
  have f := z.next.next.next.next.next.next.next
  have v := f 0 (by decide)
  have w := f 1 (by decide)
  have q := f 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  rw [show r-↑(6:Nat)+↑(1:Nat)=r-5 by omega] at w
  rw [show r-↑(6:Nat)+↑(2:Nat)=r-4 by omega] at q
  cases u <;> cases b <;> exact ⟨v,w,q⟩

theorem actual {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (u b : Bool)
    (e : t%68=19+34*b.toNat) :
    let y := place x r u
    frame y t (r-4)=b ∧ Output (frame y (t+7)) r u b := by
  have a := present h u b e
  have q := a 2 (by decide)
  rw [show r-6+↑(2:Nat)=r-4 by omega] at q
  exact ⟨q.trans (by cases u <;> cases b <;> rfl),by
    rw [Ruler.add];exact evaluate a (contact h u).2⟩

theorem single {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (u b c : Bool)
    (e : t%68=19+34*b.toNat) :
    let y := replace (frame (place x r u) t) (r-4) c
    Output (frame y 7) r u c := by
  have f : ∀ u b c, ∀ i : Fin 6,
      (if i.val=2 then c else (inputs u b).testBit i.val)=(inputs u c).testBit i.val := by
    decide
  apply evaluate
  · intro i l
    rw [replace,present h u b e _ l]
    simp only [show r-6+↑i=r-4 ↔ i=2 by omega]
    exact f u b c ⟨i,l⟩
  intro i l
  rw [replace,if_neg (by omega)]
  exact (contact h u).2 i l

end Rule30.Grid.DelayWord.Adder
