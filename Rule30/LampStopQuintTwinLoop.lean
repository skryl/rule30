import Rule30.LampStopQuintTwinPeriod

/-!
A recurring binary command is generated, consumed and relayed
indefinitely on a single row. Flipping one of these raw sites
flips every subsequent command. A periodic operand sequence
gives a common periodic exterior for both initial values.
-/
namespace Rule30.LampStop.Quint.Twin.Stream
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 300000

abbrev Bits := Nat → Bool
def relay (w : Bits) : Feed := fun k => (encode (fun b o => b ^^ o),w k)
private theorem sends (w : Bits) (k : Nat) (b o : Bool) : output ((relay w) k).1 b o=(b ^^ o) :=
  all (fun x y => x ^^ y) b o
def point (k : Nat) := -28*(k:Int)-13
def date (k : Nat) := 70*k+20
def pulse (w : Bits) (b : Bool) (k : Nat) := run (start (relay w) b) (date k) (point k)
def changed (w : Bits) (b : Bool) (k : Nat) :=
  put (run (start (relay w) b) (date k)) (point k) (!(pulse w b k))

variable {x y : Row} {w : Bits} {b : Bool} {j : Int} {n : Nat}

/-- The just-emitted physical bit is the entire next input. -/
theorem reused (w : Bits) (b : Bool) (k : Nat) :
    pulse w b k=run (start (relay w) b) (70*(k+1)) (-28*↑(k+1:Nat)-4) := by
  rw [pulse,date,point,(recurring _ _ k).2.2,(recurring _ _ (k+1)).1,value,Nat.zero_add,sends]

theorem next (w : Bits) (b : Bool) (k : Nat) :
    pulse w b (k+1)=(pulse w b k ^^ w (k+1)) := by
  rw [reused w b k,(recurring _ _ (k+1)).1,pulse,date,point,(recurring _ _ (k+1)).2.2]
  rfl

private theorem opposite (w : Bits) (n : Nat) (b : Bool) (i : Nat) :
    value (relay w) n (!b) i=(!value (relay w) n b i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value,value,ih,sends,sends]
    simp

private theorem opposed (a : Ready x (relay w) n j b) (c : Ready y (relay w) n j (!b))
    (i : Nat) :
    run y (70*i+20) (j-28*↑i-13)=(!run x (70*i+20) (j-28*↑i-13)) := by
  rw [(command a i).2.2,(command c i).2.2,opposite]
  simp

theorem live (w : Bits) (b : Bool) (k i : Nat) :
    run (changed w b k) (70*(i+1)) (point (k+1+i))=(!pulse w b (k+1+i)) := by
  have q := begin (relay w) b
  have r := redirect q k (!(pulse w b k))
  have a := advance q (k+1)
  have e : output ((relay w) (0+k)).1 (value (relay w) 0 b k)
      (value (relay w) 0 b k ^^ (!(pulse w b k)))=
      (!value (relay w) 0 b (k+1)) := by
    rw [reused,(recurring _ _ (k+1)).1]
    rw [sends]
    simp
  rw [e,show 0+k+1=0+(k+1) by omega,
    show 0-28*↑k-28=(0:Int)-28*↑(k+1:Nat) by omega,
    override,show (0:Int)-28*↑k-13=point k by unfold point;omega] at r
  have f := opposed a r i
  rw [←run_add,←run_add,show 50+(70*i+20)=70*(i+1) by omega,
    show 70*(k+1)+(70*i+20)=date (k+1+i) by unfold date;omega,
    show (0:Int)-28*↑(k+1:Nat)-28*↑i-13=point (k+1+i) by unfold point;omega] at f
  exact f

def altered (w : Bits) (b : Bool) (k : Nat) :=
  put (run (start (relay w) b) (70*k)) (-28*↑k-14) (!(w k))

/-- A single changed operand affects this and every future command. -/
theorem sensitive (w : Bits) (b : Bool) (k i : Nat) :
    run (altered w b k) (70*i+20) (point (k+i))=(!pulse w b (k+i)) := by
  have q := begin (relay w) b
  have a := advance q k
  have r := write_operand q k (!(w k))
  have e : output ((relay w) (0+k)).1 (value (relay w) 0 b k) (!(w k))=
      (!value (relay w) 0 b (k+1)) := by
    rw [value,Nat.zero_add,sends,sends]
    simp [relay]
  have u : (0:Int)-28*↑k-14= -28*↑k-14 := by omega
  cases i with
  | zero =>
    have g := command_operand q k (!(w k))
    rw [u,show (0:Int)-28*↑k-13=point k by unfold point;omega] at g
    rw [Nat.add_zero k,altered,g,pulse,date,
      point,(recurring _ _ k).2.2]
    simp [relay]
  | succ i =>
    rw [e,show 0+k+1=0+(k+1) by omega,u,
      show 0-28*↑k-28=(0:Int)-28*↑(k+1:Nat) by omega] at r
    have h := opposed (advance q (k+1)) r i
    rw [←run_add,←run_add,show 70+(70*i+20)=70*(i+1)+20 by omega,
      show 70*(k+1)+(70*i+20)=date (k+(i+1)) by unfold date;omega,
      show (0:Int)-28*↑(k+1:Nat)-28*↑i-13=point (k+(i+1)) by unfold point;omega] at h
    exact h

theorem periodic {p : Nat} (l : 0<p) (h : ∀i,n≤i → w (i+p)=w i) :
    ∃a d : Nat,0<d ∧ a+d≤bound (n+p) ∧ ∀b : Bool,
      (∀i : Int,i≤ -↑a → start (relay w) b (i-↑d)=start (relay w) false i) ∧
      (∀i : Int,0<i → start (relay w) b i=false) :=
  Repeats.common (f:=relay w) (n:=n) (p:=p) ⟨l,fun i u => by rw [relay,relay,h i u]⟩

end Rule30.LampStop.Quint.Twin.Stream
