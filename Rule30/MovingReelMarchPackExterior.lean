import Rule30.MovingReelMarchPackProgram

/-!
A repeating instruction sequence has a common eventually periodic
western exterior even when the two data bits have changed.
-/
namespace Rule30.MovingReel.March.Pack
open ForwardLoom.Braid (view)
open Diagonal.Packets.Spatial (determines)

def edge (p : Plan) (n : Nat) := elapsed p n+shift p n

theorem motion (p : Plan) (n d : Nat) :
    edge p n+d≤edge p (n+d) ∧
    edge p (n+d)+2*elapsed p n≤edge p n+2*elapsed p (n+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc n d 1,show edge p (n+d+1)=edge p (n+d)+ticks (p (n+d))+offset (p (n+d)) by
      unfold edge;rw [elapsed,shift];omega,elapsed]
    have q : offset (p (n+d))≤ticks (p (n+d)) := by
      unfold ticks offset travel
      split
      · split <;> omega
      omega
    have r : 0<ticks (p (n+d)) := by unfold ticks;omega
    omega

theorem atEdge (p : Plan) (a b : Bool) (n : Nat) (i : Int) (l : i< -(edge p n:Int)) :
    Diagonal.Packets.Ground.right (boot p a b) (elapsed p n) i=rail (skip p n) (i+edge p n) := by
  have e := (recurrence p n a b).1 (i+edge p n) (by omega)
  rw [frame,view,show -(shift p n:Int)+(i+edge p n)=i+elapsed p n by unfold edge;omega] at e
  exact e

theorem periodic (p : Plan) (n d : Nat) (pos : 0<d) (e : skip p (n+d)=skip p n) :
    ∃s r : Nat,0<r ∧ s+r≤2^(2*elapsed p (n+d)) ∧
      ∀a b j,j≤(-1:Int)-edge p (n+d)-s → boot p a b (j-r)=boot p a b j := by
  have v := motion p n d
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

end Rule30.MovingReel.March.Pack
