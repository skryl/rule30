import Rule30.ForwardLoomB75QuartetProgram

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (spins spinCost spinApply rotated)
open Strike (Cmd control controlSame Takes Region dock pin pack packSame execute extend elapsed)
open Home (loadSame batchSame)

variable {x y : Row} {j : Int} {m : Label} {v : Mode}

theorem firstSame (v : Mode) (l : j<0)
    (h : ∀s : Int,j+14915≤s → s<0 → x s=y s) :
    first v x j=first v y j := by
  apply batchSame initial guards.1 l
  intro w e b
  apply batchSame [316512] (by simp [guards.2.1]) b
  intro r a c
  apply batchSame second guards.2.2 c
  intro s z f
  apply loadSame (extra v) f
  intro u g l
  apply controlSame (p:=pre v) l (by rw [spinCost];exact (sizes v).2.2.2.2)
  intro t q d
  change j+19*↑(1:Nat)≤w at e
  change w+19*↑(1:Nat)≤r at a
  change r+19*↑(4:Nat)≤s at z
  exact h _ (by unfold Strike.length pre at q;omega) d

theorem blockSame (v : Mode) (l : j<0)
    (h : ∀s : Int,j+524288≤s → s<0 → x s=y s) :
    block v x j=block v y j := by
  apply firstSame v l
  intro w p s
  apply packSame (rest v) s
  intro r a t
  rw [lengthRest] at a
  exact h _ (by omega) t

def Begins (x y : Row) (v : Mode) (m : Label) := Contact x (payload v y) m

theorem Begins.flight (g : Begins x y v m) (b : Bool) :
    Takes (pin x b) y (enter v m b) 36 (launchTime v) (pre v) (spins (after v)) := by
  have e := Held.step (a:=extra v) (y:=control 36 (spins (after v)) y)
    (Contact.launch g b)
  have d : frame (view (run (pin x b) 59) (-36)) (cost (extra v))=
      dock (pin x b) (launchTime v) (pre v) := by
    funext j
    rw [frame,Fir.view_run,←run_add,dock,launchTime,pre,view,view]
    congr 1 <;> omega
  rw [d] at e
  exact ⟨by decide,e⟩

theorem Begins.routed (g : Begins x y v m) (b : Bool) :
    Region (pin x b) 14896 (report v m b) ∧
      Held (run (pin x b) 14896) y (startPhase v m b) := by
  obtain ⟨p,d,a,c,e⟩ := sizes v
  have f := g.flight b
  refine ⟨f.region p d (by decide) a (marks v m b) (by decide),?_⟩
  have r := f.read (by rw [spinCost];exact e)
  rw [spinApply,show Strike.length 36+launchTime v-13*pre v=14896 by
    unfold Strike.length;omega] at r
  exact r

theorem turn (g : Begins x (pack (rest v) y) v m) (b : Bool) :
    Region (pin x b) 524269 (report v m b) ∧
      Held (run (pin x b) 524269) y (packet (next v m b)) := by
  have r := g.routed b
  have a := extend (y:=y) (rest v) r.1 r.2
  rw [lengthRest,writes] at a
  exact a

end Rule30.ForwardLoom.B75.Quartet
