import Rule30.CompassBellCrestTempoFieldCarryArcoQuiet

/-! Over the moving reader's entire future the relevant cells are supplied by the new phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def camera (r : Nat → Row) (k t : Nat) := view (r (30*k+t)) (3*↑k)
def Window (r : Nat → Row) (s : Bool) (k t : Nat) :=
  ∃y,Shape y s ∧ ∀i : Int,camera r k t i=run y (t%10) (i-↑(t/10 : Nat))
def data (s : Bool) (t i : Nat) :=
  (sweep (Trill.line s) (t%10)).bits.testBit (65-t%10-t/10-i)

variable {x : Row} {r : Nat → Row} {s e f : Bool} {k t i : Nat}

theorem regular (h : Stable x s) (k t : Nat) : Window (run x) s k t := by
  refine ⟨_,h (3*k+t/10),?_⟩
  intro i
  rw [face,Fir.view_run,camera,view,view,←run_add]
  congr 1 <;> omega

theorem edited (h : Stable x false) (g : e≠f) (l : 10≤30*k+t) :
    Window (trace x e f) true k t := by
  let j := 3*k+t/10-1
  refine ⟨_,other h g j,?_⟩
  intro i
  rw [face,Fir.view_run,←run_add,←onward,camera,view,view,view]
  congr 1 <;> unfold j <;> omega

theorem Window.read (h : Window r s k t) (d : t<30) (q : i≤33) (a : 0<i ∨ 10≤t) :
    camera r k t (1-↑i)=data s t i := by
  obtain ⟨y,p,g⟩ := h
  have u : 64-t%10<(sweep (Trill.line s) (t%10)).size := Trill.enough s ⟨t%10,by omega⟩
  have v := (Trill.sweep p (show t%10<10 by omega)).1 (65-t%10-t/10-i) (by omega)
  rw [g,show 1-↑i-↑(t/10:Nat)= -64+↑(t%10:Nat)+↑(65-t%10-t/10-i:Nat) by omega]
  exact v

def code (a : Nat → Bool) :=
  if a 2 || !a 3 then 0
  else if !a 1 && a 6 && a 8 then 1
  else if a 1 && !a 6 && a 8 then 2
  else if a 1 && a 6 && !a 8 then 3 else 0
def header (x : Row) := code (fun i => x (-↑i))
def slot (j : Nat) := if j=0 then 0 else if j=1 then 11 else 15
def which (t : Nat) := if t=0 then 1 else if t=11 then 2 else if t=15 then 3 else 0

def Flags (r : Nat → Row) (k t : Nat) :=
  header (camera r k t)=which t ∧ moveAt (camera r k t)=decide (t=27)

set_option maxHeartbeats 3000000 in
theorem keys (s : Bool) : ∀t : Fin 30,
    let a := fun j => data s t.val (j+1)
    code a=which t.val ∧ Trill.moveBit a=decide (t.val=27) := by
  cases s <;> decide +kernel

theorem Window.flags (h : Window r s k t) (d : t<30) : Flags r k t := by
  let a := keys s ⟨t,d⟩
  have p (j : Nat) (l : j≤8) : camera r k t (-↑j)=data s t (j+1) := by
    rw [show -↑j=1-↑(j+1:Nat) by omega]
    exact h.read d (by omega) (by omega)
  unfold Flags header code Trill.moveAt Trill.moveBit
  dsimp only
  rw [p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),p 5 (by decide),
    p 6 (by decide),p 8 (by decide)]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
