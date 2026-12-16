import Rule30.ForwardLoomBraidBell110EastFirst

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Rotor.Front.Pair.Compass (stock)
open Holly.Home (rail)

def Idle (x : Row) := LeftEq (view x (-9)) deck ∧ Ready (view x (-9)) .rise
def rest (east : Row) : Row := fun i => if i= -5 then true else board east i

theorem oneCell (east : Row) (i : Int) : rest east i ≠ board east i ↔ i= -5 := by
  by_cases e : i= -5
  · simp [e,rest,board]
  simp [rest,e]

theorem idle (east : Row) : Idle (rest east) := by
  constructor
  · intro i l
    rw [view,rest,if_neg (by omega)]
    exact (initial east).1 i l
  intro i l
  have n : ∀j : Fin 8,(16:Nat).testBit j.val=decide (j.val=4) := by decide
  change (16:Nat).testBit i=rest east (-9+(0+↑i))
  rw [show (16:Nat).testBit i=decide (i=4) from n ⟨i,l⟩]
  by_cases m : i=4
  · subst i;rfl
  rw [rest,if_neg (by omega),board,if_neg (by omega),if_pos (by omega),
    decide_eq_false m,decide_eq_false (by omega)]

variable {x : Row} {t : Nat}

theorem Idle.flight (g : Idle x) :
    Holly.Packet (flying x) (Holly.Home.Launch (arm deck)) (enter (lap .low)) := by
  obtain ⟨l,z⟩ := Bell110.act (y:=outward.load (Holly.Home.Launch (arm deck)))
    (g.1.trans installed) g.2
  have a : Bell110.allowed .low (view x (-9) 8) := by simp [Bell110.allowed]
  have b : Pulse110.step (view x (-9) 8) Phase.rise.data=(lap .low).data := Bell110.route a
  rw [b] at z
  have p := into (s:=lap .low) (y:=Holly.Home.Launch (arm deck)) l z
  have e : view (run (Bell110.finish (view x (-9))) 18) (-10)=flying x := by
    funext i
    rw [Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view,flying,view]
    congr 1 <;> omega
  rwa [e] at p

theorem Idle.launch (g : Idle x) :
    LeftEq (active x) (arm deck) ∧ Strip (active x) 0 308 (Holly.Home.pulse 5) := by
  have a := Holly.Home.launch g.flight
  have e : Holly.Home.start (flying x)=active x := Cert.launched x
  rw [e] at a
  exact a

theorem Idle.full (g : Idle x) : Holly.Home.Trigger (extension (active x)) 5 := by
  constructor
  · intro j l
    rw [extension,g.launch.1 _ l,arm]
    split <;> rfl
  intro k l
  rw [extension,if_neg (by omega)]
  exact g.launch.2 k l

theorem Idle.travel (g : Idle x) : Holly.Home.Corridor (extension (active x)) 869 5 :=
  ⟨by decide,_,g.full,fun _ _ => rfl⟩

theorem Idle.coast (g : Idle x) (l : t≤9050) (j : Int) (a : -8228≤j) (b : j< -8218) :
    Ruler.frame (active x) t j=stock (99+t) j := by
  have h := g.travel.early (t:=t) (j:=j)
    (by change t<9086;omega) (by unfold rail;omega) (by change j< -8218;exact b)
  rw [extended _ _ _ a,h]

theorem Idle.pairs (g : Idle x) (l : t<9050) :
    Strip (Ruler.frame (active x) t) (-8228) 2 (edge t) := by
  intro k r
  rw [g.coast (by omega) _ (by omega) (by omega),edge]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem coastBits : ∀i : Fin 10,stock (99+9050) (-8228+i.val)=(348:Nat).testBit i.val :=
  by decide +kernel

theorem Idle.arrived (g : Idle x) :
    Has (face x) (-2) 10 348 := by
  intro k r
  have h := g.coast (t:=9050) (by decide) (-8228+↑k) (by omega) (by omega)
  rw [Ruler.frame,show (-8228:Int)+↑k+↑(9050:Nat)=824+(-2+↑k) by omega] at h
  rw [←East.arrived,sample,view]
  exact (coastBits ⟨k,r⟩).symm.trans h.symm

theorem Idle.front (g : Idle x) : LeftEq (face x) (tail deck) ∧ Has (face x) 0 8 87 := by
  have q := Restart.realized (x:=active x) (t:=0) (d:=9050) (j:=822)
    (c:=edge) (y:=view (tail deck) (-824)) (by
      intro r p
      rw [run,g.launch.1 _ (by omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add]
      exact g.pairs u)
  rw [Nat.zero_add] at q
  constructor
  · intro i l
    by_cases b : i< -2
    · rw [←East.arrived,sample,view,q _ (by omega),view,show (-824:Int)+(824+i)=i by omega]
    have code := (Routing.Op.ready safe (Bell110.send.load deck)).1
    rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
    · exact (g.arrived 0 (by decide)).symm.trans (code 11 (by decide))
    exact (g.arrived 1 (by decide)).symm.trans (code 12 (by decide))
  intro k l
  have a : ∀i : Fin 8,(87:Nat).testBit i.val=(348:Nat).testBit (i.val+2) := by decide
  have b := g.arrived (k+2) (by omega)
  rw [show (-2:Int)+↑(k+2:Nat)=0+↑k by omega] at b
  exact (a ⟨k,l⟩).trans b

end Rule30.ForwardLoom.Braid.Bell110Dock.East
