import Rule30.TransitSpoolRemote
import Rule30.WatchHeadContact

/-!
The two leading bits at the receiver reach a distant eight-cell
record. The record undergoes its ordinary blank-exterior evolution
until contact. Every multiple of 256 ticks restores its eight bits.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)

def spot (d : Nat) := wire d-8
variable {x : Row} {d : Nat}

theorem heading (h : Clear x d) (a : x (-1)=true) :
    frame x d (wire d+1)=true := by
  by_cases z : d=0
  · subst d;exact a
  cases b : x (-2)
  · rw [frame,HeadBoundary.clear (by omega) (fun j l u => by
      by_cases e : j= -2
      · rwa [e]
      exact h j (by omega) (by unfold wire at *;omega)),
      h _ (by omega) (by unfold wire;omega),
      show wire d+1+2*↑d= -1 by unfold wire;omega,a]
    rfl
  have q : HeadContact.Clear x (-2) (2*d-1) :=
    fun j l u => h j (by unfold wire;omega) u
  have e := q.complement b (by omega)
  rwa [HeadContact.write,show (2*d-1+1)/2=d by omega,
    show (-2:Int)-↑(2*d-1:Nat)=wire d+1 by unfold wire;omega,
    h _ (by omega) (by unfold wire;omega)] at e

private theorem fixed (y : Row) (j : Int) (b : ∀ i>j, y i=false) (r : Nat)
    (i : Int) (l : j-7≤i) : frame y (256*r) i=y i := by
  induction r with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ r ih =>
    have a := Cascade.prefix_period y j b 8 (256*r) (j-i) (by omega)
    rw [Cascade.frame,Cascade.frame,show j+↑(256*r+2^8:Nat)-(j-i)=i+↑(256*r+2^8:Nat) by omega,
      show j+↑(256*r:Nat)-(j-i)=i+↑(256*r:Nat) by omega] at a
    rw [Nat.mul_succ]
    exact a.trans ih

theorem preserved (h : Clear x d) (m : 256∣d) (j : Int) (l : spot d≤j)
    (u : j<wire d) : frame x d j=x j := by
  let y : Row := fun k => if k<wire d then x k else false
  have p : frame x d j=frame y d j := by
    apply light_cone
    intro k _ e
    by_cases b : k<wire d
    · exact (if_pos b).symm
    exact (h k (by omega) (by unfold wire at *;omega)).trans (if_neg b).symm
  have b : ∀ k>wire d-1, y k=false := fun _ a => if_neg (by omega)
  have a := fixed y (wire d-1) b (d/256) j (by unfold spot at l;omega)
  rw [Nat.mul_div_cancel' m] at a
  exact p.trans (a.trans (if_pos u))

end Rule30.Transit.Spool
