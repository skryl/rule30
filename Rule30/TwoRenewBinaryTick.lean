import Rule30.TwoRenewBinaryDeck

/-!
A written high place is a single, explicitly located cell on the
running stationary installation. Re-align both resulting orbits at
the input to the next program.
-/
namespace Rule30.Two.Renewal.Binary.Deck
open Feedback.Five Feedback Recurrent Control

def turnAt (p : Deck) (i : Nat) := p.pre.cost+3+7*i
def tick (p : Deck) (i : Nat) := 13*p.turnAt i+4
def offset (p : Deck) (i : Nat) : Int := 1-6*p.turnAt i
def site (p : Deck) (k i : Nat) : Int := p.origin k+p.offset i

def cut (p : Deck) (b : Bool) (w : Word) (i : Nat) :=
  toggle (run (p.seed b w) (p.tick i)) (p.offset i)

def edited (p : Deck) (b : Bool) (w : Word) (i : Nat) :=
  toggle (run ((p.input b w).row []) (p.tick i)) (p.site w.length i)

def restored (p : Deck) (b : Bool) (w : Word) (i : Nat) :=
  Handoff.arrival (p.turn w.length) (p.tick i) (p.cut b w i)

theorem single (p : Deck) (b : Bool) (w : Word) (i : Nat) (j : Int) :
    p.edited b w i j≠run ((p.input b w).row []) (p.tick i) j ↔ j=p.site w.length i :=
  toggle_one _ _ _

theorem front (p : Deck) (b : Bool) (w : Word) (i : Nat) :
    place (p.port b w) i=frame (p.seed b w) (p.turnAt i) := by
  rw [place,port,turnAt,frame_add,frame_add]

theorem pin (p : Deck) (b : Bool) (w : Word) (i : Nat) :
    run ((p.input b w).row []) (p.tick i) (p.site w.length i)=
      run (place (p.port b w) i) 4 1 := by
  rw [installed,p.front]
  unfold board Handoff.board Wall.place site origin size offset tick frame
  rw [translate,translate,←run_add]
  congr 1;omega

theorem shift (p : Deck) (b : Bool) (w : Word) (i : Nat) :
    p.edited b w i=Handoff.board (p.turn w.length) p.post (p.cut b w i) := by
  funext j
  rw [edited,installed]
  unfold board Handoff.board Wall.place cut site origin size
  rw [toggle,toggle,translate]
  split <;> split <;> first | rfl | omega

theorem flipped (p : Deck) (b : Bool) (w : Word) (i : Nat) :
    flip (place (p.port b w) i)=fun j => p.cut b w i (j-6*p.turnAt i) := by
  funext j
  rw [p.front]
  unfold flip cut tick offset frame
  rw [toggle,toggle,translate,←run_add]
  split <;> split <;> first | rfl | omega

theorem aligned (p : Deck) (b d : Bool) (u v : Word) :
    leave (p.port b (u++d::v)) u.length v.length=p.restored b (u++d::v) u.length := by
  funext j
  unfold leave modified resume frame
  rw [p.flipped,translate,←run_add,translate]
  unfold restored Handoff.arrival
  have a : p.turn (u++d::v).length=p.turnAt u.length+7+7*(v.length+1) := by
    rw [List.length_append,List.length_cons,turn,turnAt];omega
  rw [show 13*p.turn (u++d::v).length-p.tick u.length=
    87+13*(7*(v.length+1)) by unfold tick;omega]
  congr 1;omega

end Rule30.Two.Renewal.Binary.Deck
