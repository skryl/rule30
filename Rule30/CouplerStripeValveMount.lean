import Rule30.CouplerStripeValveCount

/-! Two literal sites on the original precursor load the
accumulator and the control. Changing them preserves the ten-cell
inverse gate, the eastern edge and the infinite spacing guarantee. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word)

def target (v : Mode) : Int := 15+↑v.val
def guard (v : Mode) : Int := target v+1
def source (v : Mode) : Int := target v+2

def device (n a : Nat) (v : Mode) (d q : Bool) : Row := fun j =>
  if j=target v then d else if j=guard v then q else Forge.plant n a 1 j

theorem literal (n a : Nat) (v : Mode) (d q : Bool) :
    device n a v d q (target v)=d ∧ device n a v d q (guard v)=q ∧
    ∀j : Int,j≠target v → j≠guard v → device n a v d q j=Forge.plant n a 1 j := by
  rw [device,if_pos rfl,device,if_neg (by unfold guard;omega),if_pos rfl]
  exact ⟨rfl,rfl,fun j h g => by rw [device,if_neg h,if_neg g]⟩

theorem unaltered (n a : Nat) (v : Mode) :
    device n a v false false=Forge.plant n a 1 := by
  have h : ∀i : Mode,Forge.west (Forge.slot 1) (target i)=false ∧
      Forge.west (Forge.slot 1) (guard i)=false := by decide +kernel
  have z := Forge.size n a 1
  have l := Forge.left n a 1
  funext j
  by_cases p : j=target v
  · rw [p,(literal n a v false false).1,l _ (by unfold target;omega),(h v).1]
  by_cases g : j=guard v
  · rw [g,(literal n a v false false).2.1,l _ (by unfold guard target;omega),(h v).2]
  exact (literal n a v false false).2.2 j p g

private theorem header {x y : Row} (h : Near x y 10)
    (j : Int) (m : Nat) (l : j+↑m≤11) : word x j m=word y j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [word,word,h _ (by omega),ih _ (by omega)]

theorem start (n a : Nat) (v : Mode) (d q : Bool) :
    Start (device n a v d q) (Forge.endAt n a 1) := by
  have e := (literal n a v d q).2.2
  have h : Near (device n a v d q) (Forge.plant n a 1) 10 := fun j l =>
    e j (by unfold target;omega) (by unfold guard target;omega)
  have p := Forge.launched n a 1
  have u := Forge.size n a 1
  refine ⟨⟨?_,?_⟩,p.2.1,p.2.2.1,?_,?_⟩
  · rw [e _ (by unfold target;omega) (by unfold guard target;omega)]
    exact p.1.1
  · intro j l
    rw [e _ (by unfold target;omega) (by unfold guard target;omega),p.1.2 _ l]
  · intro j l
    rw [h _ (by omega),p.2.2.2.1 _ l]
  rw [header h 1 10 (by omega)]
  exact p.2.2.2.2

theorem ongoing (n a : Nat) (v : Mode) (d q : Bool) :
    Forge.Ongoing (device n a v d q) := (start n a v d q).again

end Rule30.WriteChain.Valve
