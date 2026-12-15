import Rule30.ForwardEdgeState

/-!
Two pairs load the table during the first strobe and the third
already follows the input. At the first opening the survey pair
may retire. Neither the survey result nor the input length needs
to be saved.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data launch code)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program initial)
open ForwardBounce (Desk coast start point)
open ForwardLocal (Fast Live Prime System now)

def Setup (d : Nat) (x : Row) (c : Control) :=
  let a := start d x
  ∃ t z y, Prime d a t ∧ Seed x z ∧ Guide d true a z y ∧
    now d y.pose<now d (coast d a t) ∧ c=⟨⟨coast d a t,0⟩,⟨y,none⟩⟩

variable {d O : Nat} {p : Program} {Ready : Desk → Prop} {x : Row} {c c' : Control}

theorem Setup.unique (f : Fast O d Ready) (g : Setup d x c) (h : Setup d x c') :
    c=c' := by
  obtain ⟨_,_,_,i,j,k,_,rfl⟩ := g
  obtain ⟨_,_,_,i',j',k',_,rfl⟩ := h
  obtain rfl := i.unique f i'
  obtain rfl := j.unique j'
  obtain rfl := k.unique f k'
  rfl

def on (p : Program) (w : Word) :=
  Live p (Queue.Echo.rows (data p).length ((code p).row w)) (launch 0 w)

theorem setup (p : Program) (w : Word) :
    ∃ c, Setup (data p).length ((code p).row w) c ∧
      Active (launch 0 w) (on p w) 0 c (initial p w) := by
  let d := (data p).length
  let x := (code p).row w
  let a := start d x
  obtain ⟨f,g⟩ := ForwardLocal.equipped p w
  have s : System d w a (on p w) := ⟨f,g,rfl,rfl⟩
  obtain ⟨t,m,z⟩ := s.prime
  obtain ⟨u,h,k⟩ := seed p w
  obtain ⟨y,j,r⟩ := guide s.fast g s.first k
  have v := ForwardBounce.point_depth false 0 w
  have i := ForwardBounce.point_depth true 0 w
  change launch 0 w+t=point true 0 w at z
  rw [←s.first] at v
  rw [←z] at i
  have l := s.fast.move g v (Nat.le_of_lt m.forward) i (Nat.le_refl _)
  have e : Active (launch 0 w) (on p w) 0 ⟨⟨coast d a t,0⟩,⟨y,none⟩⟩ (initial p w) :=
    ⟨rfl,l,Fin.ext (by simp [initial,Queue.phase]),z,r⟩
  exact ⟨_,⟨t,u,y,m,h,j,e.marker.2,rfl⟩,e⟩

end Rule30.ForwardEdge
