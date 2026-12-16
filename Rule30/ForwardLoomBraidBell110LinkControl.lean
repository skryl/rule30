import Rule30.ForwardLoomBraidBell110EastTrain

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def finalOp : Routing.Op := ⟨7,13,1938,7⟩
def command (p : Bool) := if p then finalOp else op
def complete (y : Row) := Bell110.receive.load (outward.load (Holly.Home.Launch y))
def panel (z : Row) : Row := fun j =>
  if j< -8228 then Restart.under edge 822 9050 (view z (-824)) j else low j
def pause := complete low
def hold := complete (panel (finalOp.load (Bell110.send.load pause)))
def next (p : Bool) := if p then pause else hold
def wire (p : Bool) := (command p).load (Bell110.send.load (next p))
def base (p : Bool) := complete (panel (wire p))
def entry (east : Row) : Row := fun i =>
  if i< -9 then base false (i+9) else if i<0 then decide (i= -1) else east i
def Prime (x : Row) (s : Phase) (y : Row) :=
  LeftEq (view x (-9)) (complete y) ∧ Ready (view x (-9)) (Bell110.stage s) ∧
    Bell110.allowed s (x (-1))
def Station (x : Row) (p : Bool) := Prime x .high (panel (wire p))
def result (b : Bool) : Phase := if b then .rise else .middle
def End (x : Row) (b : Bool) := Prime x (result b) low
def labelOf (s : Phase) := label (enter (lap s))

theorem safeFinal : finalOp.Safe := ⟨by decide,by decide,by decide +kernel⟩

theorem safeCommand (p : Bool) : (command p).Safe := by
  cases p
  · exact safe
  exact safeFinal

theorem start (east : Row) : Station (entry east) false := by
  refine ⟨?_,?_,by simp [entry,Bell110.allowed]⟩
  · intro j l
    rw [view,entry,if_pos (by omega),show (-9:Int)+j+9=j by omega]
    rfl
  intro i g
  change (0:Nat).testBit i=entry east (-9+(0+↑i))
  rw [entry,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]
  simp

variable {x y : Row} {p b : Bool} {s : Phase}

theorem Prime.launch (g : Prime x s y) :
    LeftEq (active x) y ∧ Strip (active x) 0 308 (pulse (labelOf s)) := by
  obtain ⟨l,z⟩ := Bell110.act (y:=outward.load (Holly.Home.Launch y)) g.1 g.2.1
  have a : Bell110.allowed s (view x (-9) 8) := g.2.2
  rw [Bell110.route a] at z
  have u := into (s:=lap s) (y:=Holly.Home.Launch y) l z
  have e : view (run (Bell110.finish (view x (-9))) 18) (-10)=flying x := by
    funext i
    rw [Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view,flying,view]
    congr 1 <;> omega
  rw [e] at u
  have r := Holly.Home.launch u
  rw [show Holly.Home.start (flying x)=active x from Cert.launched x] at r
  exact r

theorem End.full (g : End x b) : Holly.Home.Trigger (active x) (labelOf (result b)) :=
  Prime.launch g

theorem Station.full (g : Station x p) : Holly.Home.Trigger (extension (active x)) 1 := by
  have r := Prime.launch g
  constructor
  · intro j l
    rw [extension,r.1 _ l,panel]
    split <;> rfl
  intro k l
  rw [extension,if_neg (by omega)]
  exact r.2 k l

theorem Station.cover (g : Station x p) : Holly.Home.Corridor (extension (active x)) 869 1 :=
  ⟨by decide,_,g.full,fun _ _ => rfl⟩

theorem Station.pairs (g : Station x p) {t : Nat} (l : t<9050) :
    Strip (Ruler.frame (active x) t) (-8228) 2 (edge t) := by
  intro k r
  have h := g.cover.early (t:=t) (j:= -8228+↑k)
    (by change t<9050;exact l) (by unfold rail;omega) (by unfold rail;omega)
  rw [extended _ _ _ (by omega),h,edge]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem Station.frontBits (g : Station x p) : Has (face x) (-2) 4 8 := by
  intro k r
  have h := g.cover.final (j:= -8228+↑k) (by unfold rail;omega) (by unfold rail;omega)
  change Ruler.frame (extension (active x)) 9050 (-8228+↑k)=
    (if (-8228:Int)+k= -8226 then false else stock (99+9050) (-8228+k)) at h
  rw [←extended _ _ _ (by omega),Ruler.frame,
    show (-8228:Int)+↑k+↑(9050:Nat)=824+(-2+↑k) by omega] at h
  rw [←arrived,sample,view]
  exact (finalStock ⟨k,r⟩).symm.trans h.symm

theorem Station.front (g : Station x p) : LeftEq (face x) (wire p) ∧ header (face x) := by
  have r := (Prime.launch g).1
  have q := Restart.realized (x:=active x) (t:=0) (d:=9050) (j:=822)
    (c:=edge) (y:=view (wire p) (-824)) (by
      intro i v
      rw [run,r _ (by omega),panel,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add]
      exact g.pairs u)
  rw [Nat.zero_add] at q
  constructor
  · intro i l
    by_cases a : i< -2
    · rw [←arrived,sample,view,q _ (by omega),view,show (-824:Int)+(824+i)=i by omega]
    have code := (Routing.Op.ready (safeCommand p) (Bell110.send.load (next p))).1
    cases p <;> rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
    · exact (g.frontBits 0 (by decide)).symm.trans (code 11 (by decide))
    · exact (g.frontBits 1 (by decide)).symm.trans (code 12 (by decide))
    · exact (g.frontBits 0 (by decide)).symm.trans (code 11 (by decide))
    exact (g.frontBits 1 (by decide)).symm.trans (code 12 (by decide))
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact g.frontBits 2 (by decide)
  exact g.frontBits 3 (by decide)

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
