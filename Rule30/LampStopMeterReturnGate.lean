import Rule30.LampStopMeterReturnWord

namespace Rule30.Grid.Revisit.Visit.Dispatch.Return
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Machine.Finite.Beacon
open HiddenTile (Strip tick)
open HiddenTile.Restart (under realized)
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
set_option Elab.async false

/-!
An eight-cell adapter beside the recurrent output. All four states
drive the same pair sequence for four ticks. Then
a short marker enters two passive plates and emits the high bit’s
complement at a common date.
-/

def contact (b d : Bool) : Nat := (if b then 0xda007 else 0xda407)+2^8*d.toNat
def pilot (i : Nat) := if i%2=0 then 3 else 0
def raw (b d : Bool) : Nat :=
  if b then (if d then 0x69c else 0xe64) else (if d then 0x68e else 0xd36)
def lead (d : Bool) := digits (if d then "1220" else "202121")
def pair := parse "00"
def Ready (x : Row) (e : Nat) (b d : Bool) := Strip x (↑e-3) 20 (contact b d)
def Trigger (x : Row) (e : Nat) (b d : Bool) :=
  ∀j : Nat,j<12 → x (↑e+12-↑j)=(raw b d).testBit j

variable {e : Nat} {x y z : Row} {b d : Bool}

theorem issue (h : Ready x e b d) :
    (∀t<4,Strip (Ruler.frame x t) (↑e-3) 2 (pilot t)) ∧ Trigger (run x 4) e b d := by
  have q : Strip (Ruler.frame x 0) (↑e-3) 20 (contact b d) := by
    intro i l
    rw [Ruler.frame,Int.natCast_zero,Int.add_zero,run]
    exact h _ l
  constructor
  · intro t l
    match t with
    | 0 => exact q.trim (by decide) (by cases b <;> cases d <;> decide)
    | 1 => exact q.next.trim (by decide) (by cases b <;> cases d <;> decide)
    | 2 => exact q.next.next.trim (by decide) (by cases b <;> cases d <;> decide)
    | 3 => exact q.next.next.next.trim (by decide) (by cases b <;> cases d <;> decide)
    | _+4 => omega
  intro j l
  have a := q.next.next.next.next (11-j) (by omega)
  rw [Ruler.frame,show (↑e:Int)-3+↑(11-j:Nat)+↑(4:Nat)=↑e+12-↑j by omega] at a
  have f : ∀b d : Bool,∀i : Fin 12,
      (HiddenTile.tick (HiddenTile.tick (HiddenTile.tick (HiddenTile.tick (contact b d))))).testBit (11-i.val)=(raw b d).testBit i.val := by
    decide +kernel
  exact a.trans (f _ _ ⟨j,l⟩)

theorem rewind {M : Nat} {i : Int} {c : Nat → Nat}
    (m : ∀z : Int,z<i-↑M → run x 0 z=HiddenTile.Restart.under c i M y z)
    (v : ∀t<M,HiddenTile.Strip (Ruler.frame x (0+t)) (i-↑M-↑(0:Nat)) 2 (c t)) :
    ∀z : Int,z<i → run x M z=y z := by
  simpa only [Nat.zero_add] using
    HiddenTile.Restart.realized (d:=M) (t:=0) (j:=i) (x:=x) (c:=c) (y:=y) m v

theorem restore (h : Ready x e b d)
    (w : ∀j : Int,j<↑e-3 → x j=HiddenTile.Restart.under pilot (↑e+1) 4 y j) :
    ∀j : Int,j≤↑e → run x 4 j=y j := by
  intro j l
  have m : ∀i : Int,i<↑e+1-↑(4:Nat) →
      run x 0 i=HiddenTile.Restart.under pilot (↑e+1) 4 y i := by
    intro i f
    rw [run]
    exact w i (by omega)
  have r : ∀u : Nat,u<4 →
      HiddenTile.Strip (Ruler.frame x (0+u)) (↑e+1-↑(4:Nat)-↑(0:Nat)) 2 (pilot u) := by
    intro u t
    rw [Nat.zero_add,show (↑e:Int)+1-↑(4:Nat)-↑(0:Nat)=↑e-3 by omega]
    exact (issue h).1 u t
  exact rewind (M:=4) (i:=↑e+1) (x:=x) (c:=pilot) (y:=y)
    m r j (by omega)

open Link in
theorem send (d : Bool) : Works (lead d) (register (!d)) pair 1 := by
  cases d
  · exact e35.follow e2
  exact e2.follow e26

theorem fire (h : Trigger x e b d) (n : Nat) :
    Mark (Machine.Finite.Beacon.line x (n+14+e)) (n+14) (lead d) := by
  have v : Window (Machine.Finite.Beacon.line x (n+14+e)) (n+2) (10+2) (raw b d).testBit := by
    intro j l
    rw [Machine.Finite.Beacon.line,show (↑(n+14+e:Nat):Int)-↑(n+2+j:Nat)=↑e+12-↑j by omega]
    exact h _ l
  constructor
  exact free_ok (Range.inside v) (by cases b <;> cases d <;> decide +kernel)

end Rule30.Grid.Revisit.Visit.Dispatch.Return
