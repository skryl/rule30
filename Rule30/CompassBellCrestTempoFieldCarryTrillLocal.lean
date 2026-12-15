import Rule30.CompassBellCrestTempoFieldCarryTrillObserve

/-! A fixed causal cone around any moving high-high pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def model : Row := fun i => (0x28eae6a : Nat).testBit (i+18).toNat
def middle (x : Row) (e : Bool) := run (Duo.mark x 0 e) 1
def resume (x : Row) (e f : Bool) := run (Duo.mark (middle x e) (-3) f)

def Around (x : Row) := ∀i : Int,-18≤i → i≤8 → x i=model i

variable {x y : Row} {s : Bool} {k t : Nat} {i : Int}

theorem digits : ∀i : Fin 27,run (fun j => head false (j-1)) 1 (↑i.val-18)=model (↑i.val-18) := by
  decide +kernel

theorem nearby (h : Oak.Last x false) (k : Nat) : Around (block x k 11) := by
  intro i l u
  have g := digits ⟨(i+18).toNat,by omega⟩
  dsimp only at g
  rw [show (↑(i+18).toNat:Int)-18=i by omega] at g
  rw [←g,block,show 43+30*k+11=43+10*(3*k+1)+1 by omega,run_add,←Fir.view_run]
  apply light_cone
  intro j a b
  have f := steady h (3*k+1) (j-1) (by change j-1≤8;omega)
  rw [face,view,show -22+↑(3*k+1:Nat)+(j-1)= -22+3*↑k+j by omega] at f
  exact f

theorem sameMark (g : x i=y i) (e : Bool) (z : Int) :
    Duo.mark x z e i=Duo.mark y z e i := by
  cases e <;> simp [Duo.mark,Difference.Pivot.Five.Stock.flip,g]

theorem Around.one (g : Around x) (e : Bool) (a : -17≤i) (b : i≤7) :
    middle x e i=middle model e i := by
  apply light_cone
  intro j l u
  exact sameMark (g _ (by omega) (by omega)) _ _

theorem Around.next (g : Around x) (e f : Bool) (a : -17+↑t≤i) (b : i≤7-↑t) :
    resume x e f t i=resume model e f t i := by
  apply light_cone
  intro j l u
  exact sameMark (g.one _ (by omega) (by omega)) _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
