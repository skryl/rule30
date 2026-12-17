import Rule30.TrackRibbonBoard
import Rule30.TrackForkSource

/-! Forty-eight different spacetime cells supply two X positions,
two Y positions and one new X position per group. The first X uses
the literal itself. Blank positions have every bit low. The fixed
readout discards those positions without testing the length phase. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound.RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rule30.Two.Feedback.Five (State Live)
open Packet (Has evolve)
open TrackBrake (trim)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 7000000

def program : Word := [true,true]
abbrev Point := Nat × Int

def x1 : List Point := [(1,0),(0,0),(0,-17),(0,-15),(0,-14),(0,-12),(0,-10),(0,-9)]
def x2 : List Point := [(0,-7),(2,1),(0,-6),(0,-4),(0,-3),(0,-2),(0,1),(1,-17)]
def y1 : List Point := [(1,-12),(1,-3),(1,1),(2,0),
  (2,-10),(2,-9),(2,-8),(2,-7),(2,-6),(2,-5),(2,-4),(2,-3)]
def y2 : List Point := [(2,-15),(2,-14),(2,-13),(2,2),
  (2,-12),(2,-1),(3,-9),(3,-8),(3,-7),(3,-6),(3,-5),(3,-4)]
def last : List Point := [(3,2),(3,0),(3,-14),(3,-13),(3,1),(4,-11),(4,-10),(4,-8)]

def points := x1++x2++y1++y2++last
theorem distinct : points.length=48 ∧ points.Nodup := by decide +kernel

abbrev Triple := Word × Word × Word
def banks (f : Point → Bool) : Triple :=
  (trim (x1.map f) ++ trim (x2.map f),trim (y1.map f) ++ trim (y2.map f),trim (last.map f))

def probe (r : Row) (v : Point) := run r v.1 (v.2-1)
def repeatCut (r : Row) (v : Point) :=
  if v.1<2 then probe r v else run (cut r) (v.1-2) (v.2-1)

def retained (a p : Bool) : Word := if a then [true] else if p then [] else [false]
def expected (a p : Bool) : Triple :=
  (Weave.input (Track.emit program a),TrackKiln.ledger (Track.emit program a),Weave.input (retained a p))

theorem banks_congr {f g : Point → Bool} (h : ∀v∈points,f v=g v) : banks f=banks g := by
  have d (l : List Point) (b : ∀v∈l,v∈points) : l.map f=l.map g :=
    List.map_congr_left fun v e => h v (b v e)
  rw [banks,banks,d x1,d x2,d y1,d y2,d last] <;> intro v e <;> simp [points,e]

private def offset (v : Point) : Nat := (18+v.2-v.1).toNat
private def model (k : Nat) (v : Point) := (evolve k v.1).testBit (offset v)
private def modelCut (k : Nat) (v : Point) :=
  if v.1<2 then model k v else (evolve (damage (evolve k 2)) (v.1-2)).testBit (offset v)

private theorem range (v : Point) (e : v∈points) :
    offset v+2*v.1<27 ∧ -19+↑v.1+↑(offset v)=v.2-1 := by
  exact (show points.all (fun u => decide
    (offset u+2*u.1<27 ∧ -19+↑u.1+↑(offset u)=u.2-1))=true by decide +kernel
    |> List.all_eq_true.mp) v e |> of_decide_eq_true

private theorem model_ok {r : Row} {k : Nat} (h : Has r (-19) 27 k)
    (v : Point) (e : v∈points) : probe r v=model k v := by
  obtain ⟨a,b⟩ := range v e
  have z := h.after (m:=offset v+1) v.1 (by omega)
  rw [probe,model,z (offset v) (by omega),b]

private theorem truth (a : Bool) (s : State) (h : Fold.holds true s=true) :
    banks (model (localData a s))=expected a (Fold.on true s) := by
  decide +revert +kernel

theorem pins {r y : Row} {a : Bool} {s : State} {w : Word}
    (h : Live r (a::w) y s) (l : Fold.holds true s=true) :
    banks (probe r)=expected a (Fold.on true s) :=
  (banks_congr (model_ok (covered h))).trans (truth _ _ l)

theorem clipped {r y : Row} {w : Word} (h : Live r (true::w) y 0) :
    banks (repeatCut r)=(Weave.input [true,true],TrackKiln.ledger [true],Weave.input [true]) := by
  have a := covered h
  have b := damaged (a.after (m:=23) 2 (by decide))
  refine (banks_congr (g:=modelCut (localData true 0)) ?_).trans (by decide +kernel)
  intro v e
  rw [repeatCut,modelCut]
  by_cases u : v.1<2
  · rw [if_pos u,if_pos u,model_ok a v e]
  obtain ⟨j,k⟩ := range v e
  have z := b.after (m:=offset v+1) (v.1-2) (by omega)
  rw [if_neg u,if_neg u,z (offset v) (by omega),show -17+↑(v.1-2:Nat)+↑(offset v)=v.2-1 by omega]

end Rule30.TrackRibbon
