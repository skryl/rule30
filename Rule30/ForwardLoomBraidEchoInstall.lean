import Rule30.ForwardLoomBraidEcho

/-! Both diagnostic interventions are literal one-cell changes. The
ordinary run has no changes after the initial row is installed. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Seam Watched.Control

def rail (w : Word) := Rejoin.control route (tape (script w))
def mid (w : Word) := Rejoin.control phase (rail w)
def west (w : Word) := Rejoin.control phase (mid w)
def size (w : Word) := 1860+310*(w.length+1)
def seed (a b s : Bool) (w : Word) := Watched.Control.build (west w) (input a b s)
def gateRow (a b s u : Bool) (w : Word) := Watched.Control.build (mid w) (first a b s u)
def repeatRow (a b s u v p : Bool) (w : Word) :=
  Watched.Control.build (rail w) (last a b s u v p)
def writer (a b s u v p : Bool) (w : Word) := machine w (endWord a b s u v p)
def code (a b s : Bool) := FeedRail.encoding (fun _ => 0) size west (fun _ => input a b s)
def adjust (X : Row) (i : Nat) (r : Bool) := if r then Recall.reverseAt X i else X

variable (a b s u v p : Bool) (w : Word)

theorem fixedWest : Rejoin.Wall (west w) (size w) := by
  have h : Rejoin.Wall (tape (script w)) (span (script w)) :=
    fixed _ (by rw [Rejoin.size];omega)
  have e := h.extend (by rw [span,Rejoin.size];omega) route
  have g := e.extend (by rw [routeSize];omega) phase
  have r := g.extend (by rw [phaseSize];omega) phase
  rw [phaseSize,routeSize,span,Rejoin.size] at r
  rw [size,show 1860+310*(w.length+1)=31*6+(31*6+(31*48+31*(20*(w.length+1)/2))) by omega]
  exact r

theorem installed : (code a b s).row w=seed a b s w := by
  have e := FeedRail.encoded (fun _ => 0) size west (fun _ => input a b s) w (fixedWest _)
  rw [code,e]
  funext i
  rw [FeedRail.shift]
  change seed a b s w (i-0)=seed a b s w i
  rw [Int.sub_zero]

theorem stage1 : Recall.Travel (seed a b s w) 12 (gateRow a b s false w) :=
  Rejoin.route (ready a b s) (mid w)

theorem stage2 :
    Recall.Travel (gateRow a b s u w) 12 (repeatRow a b s u false false w) :=
  Rejoin.route (reset a b s u) (rail w)

theorem stage3 : Recall.Travel (repeatRow a b s u v p w) 96 (writer a b s u v p w) := by
  have e := Rejoin.route (accepted a b s u v p) (tape (script w))
  rw [routeSize] at e
  exact e

theorem change (q : Rail) (x i : Nat) (r : Bool) :
    adjust (Watched.Control.build q x) i r=Watched.Control.build q (revise x i r) := by
  cases r
  · rfl
  exact Recall.change _ _ _

theorem earlyEdit : adjust (run (seed a b s w) 12) 44 u=gateRow a b s u w := by
  rw [(stage1 _ _ _ _).eq,gateRow,gateRow,change]
  rfl

theorem lateEdit :
    adjust (adjust (run (gateRow a b s u w) 12) 44 v) 26 p=repeatRow a b s u v p w := by
  rw [(stage2 _ _ _ _ _).eq,repeatRow,repeatRow,change,change]
  rfl

theorem oldBit : gateRow a b s u w 45=(value a b ^^ u) := by
  rw [gateRow,show (45:Int)=1+↑(44:Nat) by decide,right]
  exact firstBit _ _ _ _

theorem twoPins :
    let Y := repeatRow a b s u v p w
    Y 45=old a b u v ∧ Y 27=(s ^^ p) ∧
      Block (view Y 27) ⟨true,true,false,(s ^^ p)⟩ := by
  obtain ⟨g,h,q⟩ := returned a b s u v p
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [repeatRow,show (45:Int)=1+↑(44:Nat) by decide,right,g]
  · rw [repeatRow,show (27:Int)=1+↑(26:Nat) by decide,right,h]
  intro i l
  rw [view,repeatRow,show (27:Int)+(0+↑i)=1+↑(26+i:Nat) by omega,right,←q]
  change ((_ >>> 26)%2^9).testBit _=_
  rw [←Watched.initial _ _ _ l,Nat.testBit_shiftRight]

end Rule30.ForwardLoom.Braid.Echo
