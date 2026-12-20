import Rule30.TrackSpoolStop

/-! The four independently writable marks of the additional Y
appendant control four further letter positions. The first and
second groups can be varied simultaneously in every tested frame.
No edits are used in the orbit theorem. -/
namespace Rule30.TrackSpool.Window
open Packet Frame
set_option Elab.async false
set_option maxHeartbeats 2000000

def place (x : Row) (j : Int) (e f g h : Bool) :=
  setAt (setAt (setAt (setAt x (j-497) e) (j-527) f) (j-548) g) (j-568) h
def encode (u : Frame) (e f g h : Bool) :=
  markAt (markAt (markAt (markAt (marks u) 74 e) 44 f) 23 g) 3 h
def issue (z : Int) (u : Frame) (a b c d e f g h : Bool) :=
  place (changed z u a b c d) (origin z u+367) e f g h

theorem checkMore (u : Frame) (e f g h : Bool) :
    xBits (evolve (encode u e f g h) 8)=(e,f,g,h) := by
  cases u <;> decide +revert +kernel

theorem extraDriven (z : Int) (u : Frame) (e f g h : Bool) :
    extraX (run (place (generated z u) (origin z u+367) e f g h) 8) (origin z u+250)=(e,f,g,h) := by
  have p := rewriteAt (rewriteAt (rewriteAt (rewriteAt (extraStored z u) 74 e) 44 f) 23 g) 3 h
  rw [show origin z u+367-571+↑(74:Nat)=origin z u+367-497 by omega,
    show origin z u+367-571+↑(44:Nat)=origin z u+367-527 by omega,
    show origin z u+367-571+↑(23:Nat)=origin z u+367-548 by omega,
    show origin z u+367-571+↑(3:Nat)=origin z u+367-568 by omega] at p
  have k := xBitsAt p
  rw [show origin z u+367-117=origin z u+250 by omega] at k
  exact k.trans (checkMore _ _ _ _ _)

theorem upstream {x y : Row} {s : Int} (h : ∀ i,i<s → x i=y i)
    (t : Nat) (i : Int) (far : i+t<s) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih i (by omega),ih (i+1) (by omega)]

variable (z : Int) (u : Frame) (a b c d e f g h : Bool)

theorem west (i : Int) (l : i<origin z u+367-336) :
    issue z u a b c d e f g h i=place (generated z u) (origin z u+367) e f g h i := by
  simp only [issue,place,setAt,changed,write]
  rw [if_neg (show i≠origin z u+367-336 by omega),if_neg (show i≠origin z u+367-201 by omega),
    if_neg (show i≠origin z u+367-177 by omega),if_neg (show i≠origin z u+367-127 by omega)]

theorem east (i : Int) (l : origin z u+367-497<i) :
    issue z u a b c d e f g h i=changed z u a b c d i := by
  simp only [issue,place,setAt]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem firstY :
    ySites (issue z u a b c d e f g h) (origin z u+367)=(true,a,b,c,d) := by
  have k := east z u a b c d e f g h
  have v := generation z u
  simp only [ySites,Prod.mk.injEq] at v
  rw [ySites,k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),
    ←ySites,changed,alter,v.1]

theorem secondY :
    extraY (issue z u a b c d e f g h) (origin z u+367)=(occupied u,e,f,g,h) := by
  have k := west z u a b c d e f g h
  have v := yOccupancy z u
  simp only [extraY,allY,Prod.mk.injEq] at v
  rw [extraY,k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega)]
  simp [place,setAt,v.1]

theorem firstX :
    xSites (run (issue z u a b c d e f g h) 8) (origin z u+250)=(false,a,b,c,d,d) := by
  have k := downstream (east z u a b c d e f g h) 8
  rw [xSites,k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),
    k _ (by omega),←xSites,←replay,feedback]

theorem secondX :
    extraX (run (issue z u a b c d e f g h) 8) (origin z u+250)=(e,f,g,h) := by
  have k := upstream (west z u a b c d e f g h) 8
  rw [extraX,k _ (by omega),k _ (by omega),k _ (by omega),k _ (by omega),←extraX,extraDriven]

theorem issueStock : Stock (issue z u a b c d e f g h) (origin z u+367) true := by
  intro i l
  rw [east _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  exact changedStock _ _ _ _ _ _ _ l

theorem outputStock :
    Stock (run (issue z u a b c d e f g h) 8) (origin z u+250) false := by
  intro i l
  rw [downstream (east z u a b c d e f g h) _ _ (by omega)]
  exact replayStock _ _ _ _ _ _ _ l

end Rule30.TrackSpool.Window
