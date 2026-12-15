import Rule30.HiddenTileIvyBudSites

/-! One writer or child edit suppresses the hidden write.
Conversely, a single edit at the hidden site reverses the
next ordinary packet and every later generation. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot encode older newer)
open Twig (Raw Strike)
open Fir (view)

def veto (x : Row) (n k d j : Nat) :=
  Alder.change x (length n*k+(15977+d)) (943+↑j)
def swap (x : Row) (n k u : Nat) :=
  Alder.change x (length n*k+moment n (u+1)) (16856+position n (u+1)+10)

structure Resume (r : Nat → Row) (n k : Nat) (b : Bool) : Prop where
  packet : Aligned (machine (r (length n*(k+1)))) n (recovered b)
  law : ∀t,r (length n*(k+1)+t)=run (r (length n*(k+1))) t

variable {x : Row} {r : Nat → Row} {i : Slot} {b : Bool} {n k d j u : Nat}

theorem swap.local (x : Row) (n k u t : Nat) :
    machine (swap x n k u (length n*k+t))=modify (orbit (machine x) n k) n u t := by
  rw [machine,swap,Alder.resume,Willow.view_change,orbit,machine,Fir.view_run,modify,
    show 16856+position n (u+1)+10-16856=position n (u+1)+10 by omega]

theorem veto.local (x : Row) (n k d j t : Nat) :
    machine (veto x n k d j (length n*k+t))=Twig.change (orbit (machine x) n k) d j t := by
  rw [machine,veto,Alder.resume,Willow.view_change,orbit,machine,Fir.view_run,Twig.change,
    show (943:Int)+↑j-16856= -15913+↑j by omega]

theorem Ready.switched (g : Ready x n i) (k : Nat) (l : u≤n) :
    Resume (swap x n k u) n k (!(product i)) := by
  constructor
  · rw [Nat.mul_succ,swap.local]
    have z := (Running.atTurn g k).switched l
    rw [state] at z
    split at z
    · exact z
    rw [next,product.recovered] at z
    exact z
  intro t
  exact Pine.afterEdit _ _ _ (by
    rw [Nat.mul_succ]
    apply Nat.add_le_add_left
    unfold moment length stamp
    omega : length n*k+moment n (u+1)≤length n*(k+1)) _ _

theorem Ready.edited (g : Ready x n i) (h : Bud.occupied x n k) (v : Strike d j) :
    Travel (Twig.change (orbit (machine x) n k) d j)
      (Willow.pair false (newer (state i k))) n (supply n) := by
  have z := Running.atTurn g k
  have a : state i k=Willow.pair true (newer (state i k)) := by
    rw [←(g.occupied k).mp h,Twig.pair.restore]
  rw [a] at z
  exact z.changed v

theorem Ready.lost (g : Ready x n i) (h : Bud.occupied x n k) (v : Strike d j) :
    Resume (veto x n k d j) n k false := by
  constructor
  · rw [Nat.mul_succ,veto.local]
    have z := (g.edited h v).output
    rw [next,product,Willow.pair.left,Bool.false_and] at z
    exact z
  intro t
  exact Pine.afterEdit _ _ _ (by
    rw [Nat.mul_succ]
    apply Nat.add_le_add_left
    unfold length
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega :
    length n*k+(15977+d)≤length n*(k+1)) _ _

theorem Ready.erased (g : Ready x n i) (h : Bud.occupied x n k) (v : Strike d j) (l : u≤n) :
    bit (veto x n k d j) n k u=false := by
  have e := ((g.edited h v).stored l).hidden
  rw [product,Willow.pair.left,Bool.false_and,checkpoint,←veto.local,view,machine,view] at e
  rw [bit,Int.add_assoc]
  exact e

theorem Resume.raw (g : Resume r n k b) (u : Nat) :
    Raw (panel r n (k+1+u)) b := by
  have h : Ready (r (length n*(k+1))) n (recovered b) := g.packet.start
  have e := h.raw u
  rw [panel,Nat.mul_add,Nat.add_assoc,g.law]
  have v : older (state (recovered b) u)=b := by
    rw [state]
    split <;> simp [next,product.recovered,recovered,product,Willow.pair.left,Willow.pair.right]
  rw [v] at e
  exact e

end Rule30.HiddenTile.Ivy.Bud
