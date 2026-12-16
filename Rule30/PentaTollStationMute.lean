import Rule30.PentaTollDevice

/-! An ordinary low admission and a new quiet key. Either
preserves four packet states. The quiet key keeps the *same*
cell low eight ticks later in every one of those states. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held)
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 4000
variable {x y : Row} {s : Five.State} {b : Bool} {q : Nat} {w : List Nat}

def muted := [148921,140453,140453,140453]
def result (s : Five.State) : Five.State := [2,3,0,1,0][s.val]!
def route (s : Five.State) : Dense.Steps := [
  [(5,"13333"),(6,"13333"),(6,"33331"),(9,"31333")],
  [(7,"1133113"),(9,"31333"),(9,"13333"),(8,"13333")],
  [],
  [(8,"13333"),(9,"31333"),(10,"13333"),(10,"33313")],
  [(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333")]][s.val]!

theorem safe : muted.all Dense.safe=true := by decide +kernel

theorem checked (s : Five.State) (h : s≠2) :
    Five.check (result s) muted (route s) 8 (Five.packet s)=true := by
  decide +revert +kernel

theorem closed (h : Held x (Dense.load muted y) s) (g : s≠2) :
    Held (Recurrent.frame x 4) y (result s) :=
  Five.run_all (s:=result s) (qs:=muted) (ps:=route s) safe h.base h.data (checked s g)

def bulb (q : Nat) (s : Five.State) :=
  (evolve (join 1 19 q (Five.packet s)) 8).testBit 10

theorem reads (h : Held x (Dense.load (q::w) y) s) (g : Dense.safe q=true) :
    x (-1)=q.testBit 18 ∧ run x 8 (-1)=bulb q s := by
  have v := Routing.Op.readied (y:=Dense.load w y) (Dense.shielded g) h.base
  have z : Has x (-19) 19 q := v.1
  have a := (z.append (m:=8) h.data).after (m:=11) 8 (by decide)
  exact ⟨(z 18 (by decide)).symm,(a 10 (by decide)).symm⟩

theorem quiet (h : Held x (Dense.load muted y) s) (g : s≠2) :
    x (-1)=false ∧ run x 8 (-1)=false := by
  have a := reads (q:=148921) (w:=[140453,140453,140453]) (y:=y) h (by decide +kernel)
  exact ⟨a.1,a.2.trans ((by decide +kernel : ∀i : Five.State,i≠2 → bulb 148921 i=false) s g)⟩

theorem shows (h : Held x (Five.slot b y) s) :
    x (-1)=b ∧ run x 8 (-1)=bulb (Five.code b) s := by
  have g := Five.safe b
  rw [Five.commands,List.all_cons,Bool.and_eq_true] at g
  have q := reads (q:=Five.code b) (w:=[Five.code false,Five.code false]) (y:=y) h g.1
  exact ⟨q.1.trans (by cases b <;> decide),q.2⟩

end Rule30.Penta.Toll.Station
