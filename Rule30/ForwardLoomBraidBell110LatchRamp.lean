import Rule30.ForwardLoomBraidBell110LatchGate

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

variable {x y : Row} {b : Bool} {m : Mode}

theorem At.full {z : Row} (g : At x m (panel z)) : Holly.Home.Trigger (extension (active x)) (labelOf (phase m)) := by
  have r := Prime.launch g
  constructor
  · intro j l
    rw [extension,r.1 _ l,panel]
    split <;> rfl
  intro k l
  rw [extension,if_neg (by omega)]
  exact r.2 k l

theorem Ramp.cover (g : Ramp x b y) : Holly.Home.Corridor (extension (active x)) 869 (labelOf (phase (Latch.label b))) :=
  ⟨by decide,_,At.full g,fun _ _ => rfl⟩

theorem Ramp.pairs (g : Ramp x b y) {t : Nat} (l : t<9050) :
    Strip (Ruler.frame (active x) t) (-8228) 2 (edge t) := by
  intro k r
  have h := g.cover.early (t:=t) (j:= -8228+↑k)
    (by cases b
        · change t<9050;exact l
        · change t<9086;omega) (by unfold rail;omega)
    (by cases b
        · change (-8228:Int)+↑k< -8226;omega
        · change (-8228:Int)+↑k< -8218;omega)
  rw [extended _ _ _ (by omega),h,edge]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem Ramp.listening (g : Ramp x false y) : Has (face x) (-2) 4 8 := by
  intro k r
  have h := g.cover.final (j:= -8228+↑k) (by unfold rail;omega) (by change (-8228:Int)+↑k≤ -8225;omega)
  change Ruler.frame (extension (active x)) 9050 (-8228+↑k)=
    (if (-8228:Int)+k= -8226 then false else stock (99+9050) (-8228+k)) at h
  rw [←extended _ _ _ (by omega),Ruler.frame,
    show (-8228:Int)+↑k+↑(9050:Nat)=824+(-2+↑k) by omega] at h
  rw [←arrived,sample,view]
  exact (finalStock ⟨k,r⟩).symm.trans h.symm

theorem Ramp.sleeping (g : Ramp x true y) :
    Has (face x) (-2) 10 348 := by
  intro k r
  have h := g.cover.early (t:=9050) (j:= -8228+↑k)
    (by change 9050<9086;decide) (by unfold rail;omega)
    (by change (-8228:Int)+↑k< -8218;omega)
  rw [←extended _ _ _ (by omega),Ruler.frame,show (-8228:Int)+↑k+↑(9050:Nat)=824+(-2+↑k) by omega] at h
  rw [←East.arrived,sample,view]
  exact (coastBits ⟨k,r⟩).symm.trans h.symm

theorem Ramp.front (g : Ramp x b y) : LeftEq (face x) (wire y) := by
  have r := (Prime.launch g).1
  have q := Restart.realized (x:=active x) (t:=0) (d:=9050) (j:=822)
    (c:=edge) (y:=view (wire y) (-824)) (by
      intro i v
      rw [run,r _ (by omega),panel,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add]
      exact g.pairs u)
  rw [Nat.zero_add] at q
  intro i l
  by_cases a : i< -2
  · rw [←arrived,sample,view,q _ (by omega),view,show (-824:Int)+(824+i)=i by omega]
  have z := (Routing.Op.ready safe (Bell110.send.load y)).1
  cases b <;> rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
  · exact (g.listening 0 (by decide)).symm.trans (z 12 (by decide))
  · exact (g.listening 1 (by decide)).symm.trans (z 13 (by decide))
  · exact (g.sleeping 0 (by decide)).symm.trans (z 12 (by decide))
  exact (g.sleeping 1 (by decide)).symm.trans (z 13 (by decide))

theorem Ramp.packet (g : Ramp x false y) : header (face x) := by
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact g.listening 2 (by decide)
  exact g.listening 3 (by decide)

theorem Ramp.closed (g : Ramp x true y) : Has (face x) 0 8 87 := by
  intro k l
  have a : ∀i : Fin 8,(87:Nat).testBit i.val=(348:Nat).testBit (i.val+2) := by decide
  have z := g.sleeping (k+2) (by omega)
  rw [show (-2:Int)+↑(k+2:Nat)=0+↑k by omega] at z
  exact (a ⟨k,l⟩).trans z

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
