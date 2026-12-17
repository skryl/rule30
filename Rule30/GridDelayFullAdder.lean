import Rule30.GridDelayReceiver

/-!
A nine-cell receiver adds two independent literal inputs and the
low bit of the stored delay. On contact the delay bit is visible
at ray r−4. Ten ticks later carry and sum occupy r−9 and r−8.
-/
namespace Rule30.Grid.DelayWord.FullAdder
open HiddenTile (Strip)
open ForwardLoom.Weave (tip)
open Adder (Contact)
open Receiver (state evolved place flip)
open Ruler (frame)

def literal (u v : Bool) := 289+2*(!u).toNat+4*v.toNat
def carry (u v b : Bool) := (u && v) || ((u ^^ v) && b)
def sum (u v b : Bool) := u ^^ v ^^ b
def answer (u v b : Bool) := (carry u v b).toNat+2*(sum u v b).toNat

def packed (u v b : Bool) :=
  2^9*tip false+state 9 (literal u v) (19+34*b.toNat)

theorem bits (u v b : Bool) :
    (packed u v b).testBit 5=b ∧
    (evolved 10 (packed u v b))%4=answer u v b ∧
    (evolved 10 (packed u v b ^^^ 2^5)).testBit 1=(!sum u v b) ∧
    (evolved 10 (packed u v b ^^^ 2^9))%4=
      (answer u v b ^^^ if v || b then 1 else 2) := by
  cases u <;> cases v <;> cases b <;> decide +kernel

theorem gates (u v b : Bool) :
    (answer u v b).testBit 0=carry u v b ∧ (answer u v b).testBit 1=sum u v b ∧
    2*(carry u v b).toNat+(sum u v b).toNat=u.toNat+v.toNat+b.toNat := by
  cases u <;> cases v <;> cases b <;> decide

def row (x : Row) (r : Int) (u v : Bool) := place x r 9 (literal u v)

theorem independent (x : Row) (r : Int) (u v : Bool) (i : Int) :
    (row x r (!u) v i≠row x r u v i ↔ i=r-8) ∧
    (row x r u (!v) i≠row x r u v i ↔ i=r-7) := by
  have f : ∀ a b, ∀ j : Fin 9,
      ((literal (!a) b).testBit j.val≠(literal a b).testBit j.val ↔ j.val=1) ∧
      ((literal a (!b)).testBit j.val≠(literal a b).testBit j.val ↔ j.val=2) := by decide
  unfold row place
  split
  · have q := f u v ⟨(i-(r-↑(9:Nat))).toNat,by omega⟩
    dsimp only at q
    rw [q.1,q.2]
    omega
  simp only [ne_eq,not_true_eq_false,false_iff]
  omega

theorem incoming {x : Row} {r : Int} {t : Nat} (h : Contact x r t)
    (u v b : Bool) (e : t%68=19+34*b.toNat) :
    Strip (frame (row x r u v) t) (r-9) 43 (packed u v b) := by
  have a : literal u v<2^9 := by cases u <;> cases v <;> decide
  have z := Receiver.waiting h a t (Nat.le_refl _)
  have f : state 9 (literal u v) 68=literal u v := by cases u <;> cases v <;> decide +kernel
  rw [Receiver.wrapped (by decide) (by decide) f t,e] at z
  exact HiddenTile.Pace.join (l:=9) z (Receiver.contact h _ _).2 (Receiver.small a _)

theorem outputs {x : Row} {r : Int} {t : Nat} (h : Contact x r t)
    (u v b : Bool) (e : t%68=19+34*b.toNat) :
    let y := row x r u v
    frame y t (r-4)=b ∧
    frame y (t+10) (r-9)=carry u v b ∧ frame y (t+10) (r-8)=sum u v b := by
  have z := incoming h u v b e
  have f := z 5 (by decide)
  rw [show r-9+↑(5:Nat)=r-4 by omega,(bits ..).1] at f
  have a := (Receiver.cone z 10).trim (m:=2) (by decide) (bits ..).2.1
  have c := a 0 (by decide)
  have s := a 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero,←Ruler.add,(gates ..).1] at c
  rw [show r-9+↑(1:Nat)=r-8 by omega,←Ruler.add,(gates ..).2.1] at s
  exact ⟨f,c,s⟩

/-- Changing only the just-received parity cell changes the sum.
Changing only the leading cell of the pulse changes exactly one output. -/
theorem interventions {x : Row} {r : Int} {t : Nat} (h : Contact x r t)
    (u v b : Bool) (e : t%68=19+34*b.toNat) :
    let y := frame (row x r u v) t
    frame (flip y (r-4)) 10 (r-8)=(!sum u v b) ∧
    Strip (frame (flip y r) 10) (r-9) 2
      (answer u v b ^^^ if v || b then 1 else 2) := by
  have z := incoming h u v b e
  have f := Receiver.cone (Receiver.toggle z 5) 10 1 (by decide)
  rw [show r-9+↑(5:Nat)=r-4 by omega,show r-9+↑(1:Nat)=r-8 by omega,(bits ..).2.2.1] at f
  have p := (Receiver.cone (Receiver.toggle z 9) 10).trim (m:=2) (by decide) (bits ..).2.2.2
  rw [show r-9+↑(9:Nat)=r by omega] at p
  exact ⟨f,p⟩

theorem delivered (x q : Word) (h : x.length=q.length) (k : Nat) (u v : Bool) :
    let t := Order.eta x q k
    let r := Drift.ray k
    let b := Receiver.bit x q k
    let y := row (Order.native x q) r u v
    frame y t (r-4)=b ∧
    frame y (t+10) (r-9)=carry u v b ∧ frame y (t+10) (r-8)=sum u v b :=
  outputs (Receiver.ready x q h k) u v _ (Receiver.schedule x q k)

end Rule30.Grid.DelayWord.FullAdder
