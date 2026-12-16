import Rule30.PentaTollEastQuartetStream

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 650

/-! A finite eastern word can vary with the input. All words
share the same periodic left tail and blank right tail. -/

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)
open HiddenTile.Holly.Home (period)
variable {p : Program} {n r : Nat}

def Repeats (p : Program) (n r : Nat) := 0<r ∧ ∀i,n≤i → p (i+r)=p i

def install (p : Program) (n r : Nat) (a : Register) : Encoding :=
  let base := fun m => Diagonal.Packets.Spatial.encode (row p 0 []) (69537*(n+r)) (139074*(n+r)) (8+m) (row p a)
  {base 0 with data := fun w => (base w.length).data w}

theorem shared (h : Repeats p n r) : supply p (n+r)=supply p n := by
  have e (k i : Nat) (l : n≤i) : build p (i+r) k=build p i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 i l,show i+r+1=i+1+r by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,e _ _ (by omega)]

theorem returned (h : Repeats p n r)
    (j : Int) (l : j≤ -1-↑(69537*(n+r):Nat)) :
    right (row p 0 []) (69537*(n+r)) j=
      right (row p 0 []) (69537*n) (j+↑(69537*r:Nat)) := by
  let i := j+69537*(↑(n+r:Nat):Int)
  have a := (runs (seed p 0 []) (n+r)).base i (by unfold i;omega)
  have b := (runs (seed p 0 []) n).base i (by unfold i;omega)
  rw [shared h] at a
  rw [right,right,show j+↑(69537*(n+r):Nat)=i by unfold i;omega,
    show j+↑(69537*r:Nat)+↑(69537*n:Nat)=i by unfold i;omega]
  exact a.trans b.symm

theorem determined (h : Repeats p n r) :
    Determined (row p 0 []) (-1-↑(69537*(n+r):Nat)) (139074*(n+r)) := by
  have q := h.1
  rw [show 139074*(n+r)=2*(69537*(n+r)) by omega]
  exact determines (d:=69537*r) (s:=69537*n) (by omega) (by omega) (returned h)

theorem built (h : Repeats p n r) (a : Register) (u : List Bool) :
    (install p n r a).row u=row p a u := by
  apply (determined h).encoded (m:=8+u.length) (f:=row p a)
  · intro j l
    rw [row,row,if_pos l,if_pos l]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem recurrent (h : Repeats p n r) (a : Register) (u : List Bool) (i : Nat) :
    let x := (install p n r a).row u
    Held (run x (period*i)) (supply p i) (state p x a i) := by
  rw [built h]
  exact runs (seed p a u) i


end Rule30.Penta.Toll.East.Quartet
