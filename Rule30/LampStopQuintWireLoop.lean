import Rule30.LampStopQuintWirePeriod

/-!
A recurring binary command is generated, consumed and relayed
indefinitely on a single row. Flipping one of these raw sites
flips every subsequent command. A periodic operand sequence
gives a common periodic exterior for both initial values.
-/
namespace Rule30.LampStop.Quint.Wire.Stream
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Bits := Nat → Bool
def relay (w : Bits) : Feed := fun k => ⟨fun b o => b ^^ o,w k⟩
def point (k : Nat) := -208*(k:Int)-30
def date (k : Nat) := 522*k+42
def pulse (w : Bits) (b : Bool) (k : Nat) := run (start (relay w) b) (date k) (point k)
def changed (w : Bits) (b : Bool) (k : Nat) :=
  put (run (start (relay w) b) (date k)) (point k) (!(pulse w b k))

variable {x y : Row} {w : Bits} {b : Bool} {j : Int} {n : Nat}

/-- The just-emitted physical bit is the entire next input. -/
theorem reused (w : Bits) (b : Bool) (k : Nat) :
    pulse w b k=run (start (relay w) b) (522*(k+1)) (-208*↑(k+1:Nat)-4) := by
  rw [pulse,date,point,(recurring _ _ k).2,(recurring _ _ (k+1)).1,value,Nat.zero_add]
  rfl

theorem next (w : Bits) (b : Bool) (k : Nat) :
    pulse w b (k+1)=(pulse w b k ^^ w (k+1)) := by
  rw [reused w b k,(recurring _ _ (k+1)).1,pulse,date,point,(recurring _ _ (k+1)).2]
  rfl

private theorem opposite (w : Bits) (n : Nat) (b : Bool) (i : Nat) :
    value (relay w) n (!b) i=(!value (relay w) n b i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value,value,ih,Job.result,Job.result,relay]
    simp

private theorem opposed (a : Ready x (relay w) n j b) (c : Ready y (relay w) n j (!b))
    (i : Nat) :
    run y (522*i+42) (j-208*↑i-30)=(!run x (522*i+42) (j-208*↑i-30)) := by
  rw [(command a i).2,(command c i).2,opposite]
  simp

theorem live (w : Bits) (b : Bool) (k i : Nat) :
    run (changed w b k) (522*(i+1)) (point (k+1+i))=(!pulse w b (k+1+i)) := by
  have q := begin (relay w) b
  have r := redirect q k (!(pulse w b k))
  have a := advance q (k+1)
  have e : response ((relay w) (0+k)).table (value (relay w) 0 b k) (!(pulse w b k))=
      (!value (relay w) 0 b (k+1)) := by
    rw [reused,(recurring _ _ (k+1)).1]
    unfold response
    change (_ ^^ (_ ^^ _))=_
    simp
  rw [e,show 0+k+1=0+(k+1) by omega,
    show 0-208*↑k-208=(0:Int)-208*↑(k+1:Nat) by omega,
    forced,show (0:Int)-208*↑k-30=point k by unfold point;omega] at r
  have f := opposed a r i
  rw [←run_add,←run_add,show 480+(522*i+42)=522*(i+1) by omega,
    show 522*(k+1)+(522*i+42)=date (k+1+i) by unfold date;omega,
    show (0:Int)-208*↑(k+1:Nat)-208*↑i-30=point (k+1+i) by unfold point;omega] at f
  exact f

theorem periodic {p : Nat} (l : 0<p) (h : ∀i,n≤i → w (i+p)=w i) :
    ∃a d : Nat,0<d ∧ a+d≤bound (n+p) ∧ ∀b : Bool,
      (∀i : Int,i≤ -↑a → start (relay w) b (i-↑d)=start (relay w) false i) ∧
      (∀i : Int,0<i → start (relay w) b i=false) :=
  Repeats.common (f:=relay w) (n:=n) (p:=p) ⟨l,fun i u => by rw [relay,relay,h i u]⟩

end Rule30.LampStop.Quint.Wire.Stream
