import Rule30.MarchToggleProgram

/-!
For every eventually periodic program the western field is
eventually periodic. The same field works for every input pair.
It is unnecessary for the pair itself to have returned.
-/
namespace Rule30.MovingReel.March.Toggle
open ForwardLoom.Braid (view)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def edge (p : Plan) (n : Nat) := elapsed p n+shift p n

theorem edgeAdvance (p : Plan) (n d : Nat) :
    edge p n+d≤edge p (n+d) ∧
    edge p (n+d)+2*elapsed p n≤edge p n+2*elapsed p (n+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc n d 1,show edge p (n+d+1)=edge p (n+d)+time (p (n+d))+distance (p (n+d)) by
      unfold edge;rw [elapsed,shift];omega,elapsed]
    unfold time distance
    omega

theorem atEdge (p : Plan) (a b : Bool) (n : Nat) (i : Int) (l : i< -(edge p n:Int)) :
    right (boot p a b) (elapsed p n) i=rail (skip p n) (i+edge p n) := by
  have e := (recurrence p a b n).west (i+edge p n) (by omega)
  rw [frame,view,show -(shift p n:Int)+(i+edge p n)=i+elapsed p n by unfold edge;omega] at e
  exact e

theorem periodic (p : Plan) (n d : Nat) (pos : 0<d) (e : skip p (n+d)=skip p n) :
    ∃s r : Nat,0<r ∧ s+r≤2^(2*elapsed p (n+d)) ∧
      ∀a b j,j≤(-1:Int)-edge p (n+d)-s → boot p a b (j-r)=boot p a b j := by
  have v := edgeAdvance p n d
  have h := determines (r:=boot p false false) (a:= -1-edge p (n+d))
    (d:=edge p (n+d)-edge p n) (s:=elapsed p n) (t:=elapsed p (n+d))
    (by omega) (by omega) (by
      intro i l
      rw [atEdge _ _ _ _ _ (by omega),atEdge _ _ _ _ _ (by omega),e]
      congr 1;omega)
  obtain ⟨s,r,f,g,m⟩ := h.repeats
  refine ⟨s,r,f,g,fun a b j l=>?_⟩
  rw [independent p a b false false _ (by omega) (by omega),
      independent p a b false false j (by omega) (by omega),m j l]

end Rule30.MovingReel.March.Toggle
