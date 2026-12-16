import Rule30.CyclicScanHornRepairFlow

/-! The two post-emission edits leave the entire western continuation and the arbitrary eastern exterior intact. Three ordinary spins repair the packet, with different physical register values. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame)
open HiddenTile
open Fir (view)

def listed : Edit → Int → Bool
  | nick,j => decide (j=5)
  | skipTwin _,j => decide (j=2 ∨ j=3 ∨ j=5 ∨ j=6 ∨ j=7)

def switch (e : Edit) (x : Row) : Row := fun j => xor (listed e j) (x j)

def box : Edit → Nat
  | nick => 320
  | skipTwin _ => 396

def path : Edit → Two.Feedback.Control.Dense.Steps
  | nick => [(12,"33313"),(11,"33313"),(14,"33313")]
  | skipTwin _ => [(10,"33331"),(12,"33331"),(13,"33331")]

def batch3 := [327684,327684,327684]

theorem threeSafe : batch3.all guard=true := by
  have g := safe 0
  change (guard 327684 && true)=true at g
  have r : guard 327684=true := by simpa using g
  simp [batch3,r]

set_option maxRecDepth 5000
set_option maxHeartbeats 250000

theorem checkedEdit (e : Edit) :
    let i := apply (op 26).pre (virtual e)
    check (width i) (data i) batch3 (path e) 9 (box e)=true := by
  cases e with
  | nick => decide +kernel
  | skipTwin r =>
    change check (width 1) (data 1) batch3 (path (skipTwin 0)) 9 396=true
    decide +kernel

variable {x y : Row} {o : Op} {i : Phase}

theorem update (e : Edit) (g : Held x y 4) :
    Stored (switch e x) y 9 (box e) := by
  constructor
  · intro j l
    have h : listed e j=false := by cases e <;> simp [listed] <;> omega
    rw [switch,h,g.base j l,Bool.false_xor]
  have q : ∀n : Fin 9,(box e).testBit n.val=
      xor (listed e (0+↑n.val)) ((data 4).testBit n.val) := by
    cases e with
    | nick => decide
    | skipTwin r =>
      change ∀n : Fin 9,(396:Nat).testBit n.val=
        xor (listed (skipTwin 0) (0+↑n.val)) ((data 4).testBit n.val)
      decide
  intro j l
  rw [switch,q ⟨j,l⟩]
  exact congrArg (xor (listed e (0+↑j))) (g.word j l)

/-- The altered packet need not match any of the nine ordinary states.
It has the exact ordinary flight after three protected spins. -/
def Flying (x y : Row) (o : Op) (i : Phase) :=
  Flight o.alt (frame x (cost o.pre)) 1031 (apply o.pre i) (load o.post y)

theorem recoverFrame (e : Edit) (z : Row) (g : Held x (load (op 26).pre z) 4) :
    Held (frame (switch e x) (cost (op 26).pre)) z (apply (op 26).pre (virtual e)) := by
  have h : Stored (switch e x) (batch batch3 z) 9 (box e) := update e g
  exact Holly.route (x:=switch e x) (y:=z) (qs:=batch3) (n:=9) (a:=box e)
    (w:=width (apply (op 26).pre (virtual e))) (b:=data (apply (op 26).pre (virtual e)))
    (ps:=path e) threeSafe h (checkedEdit e)

theorem recover (e : Edit) (g : Held x (turn (op 26) y) 4) :
    Flying (switch e x) y (op 26) (virtual e) := by
  exact ⟨by decide,recoverFrame e (issue (op 26).alt 1031 (load (op 26).post y)) g⟩

theorem Flying.returned (g : Flying x y o i) :
    Held (run x period) y (effect o i) := by
  have b := Held.step (a:=o.post) (y:=y) (Flight.read g)
  have e : frame (view (run (frame x (cost o.pre)) (1847+10*1031+13*(landing o.alt).length))
      (↑(1031:Nat)-971-6*↑(landing o.alt).length)) (cost o.post)=run x period := by
    have h := o.fits
    have q : frame x (cost o.pre)=view (run x (13*cost o.pre)) (-6*↑(cost o.pre)) := by
      funext j
      rw [frame,view]
      congr 1 <;> omega
    funext j
    rw [q,frame,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view]
    unfold period;congr 1 <;> omega
  rwa [e] at b

end Rule30.CyclicScan.HornRepair
