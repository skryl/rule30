import Rule30.CouplerStripeForgeFlow

/-! All output positions can be referenced to the report at
contact. Moving this origin changes no repair times or arithmetic
readings. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def focus (x : Row) (t : Nat) := shift (run x t) (port t)

theorem coincide (x : Row) (n a b : Nat) :
    focus x (delay n a b)=focus (grown x n a) b := by
  have g := charged n a
  funext j
  rw [focus,focus,grown,shifted,←run_add]
  dsimp only [shift]
  rw [show (↑(charge n a):Int)+(port b+j)=port (delay n a b)+j by
    unfold port head delay;omega]
  rfl

private theorem movingStage (x : Row) (b j : Nat) :
    stage (shift x (port b)) 0 j=stage x (head b) j := by
  simp [stage,shift,port]

private theorem movingWait (x : Row) (b i t : Nat) :
    Duplex.Wait (shift x (port b)) i t ↔ Duplex.Wait x (head b+i) t := by
  have e (j : Nat) : Duplex.settled (run (shift x (port b)) j) i ↔
      Duplex.settled (run x j) (head b+i) := by
    rw [shifted,Duplex.settled,Duplex.settled]
    dsimp only [shift]
    rw [show port b+(2*↑i+1)=2*↑(head b+i:Nat)+1 by unfold port;omega,
      show port b+(2*↑i+2)=2*↑(head b+i:Nat)+2 by unfold port;omega]
  simp only [Duplex.Wait,e]

private theorem movingReturn (x : Row) (b t : Nat) :
    Return (shift x (port b)) 0 t ↔ Return x (head b) t := by
  have e (u : Nat) : reset (run (shift x (port b)) u) 0 ↔
      reset (run x u) (head b) := by
    rw [shifted]
    have g (j : Nat) : stripe (2*↑(head b)+↑j)=stripe j := evenStripe _ _ (by omega)
    simp [reset,movingStage,g]
  simp only [Return,e]

private theorem movingTag (x : Row) (b : Nat) :
    tag (shift x (port b)) 0=tag x (head b) := by simp only [tag,movingStage]

private theorem movingValue (x : Row) (n b : Nat) :
    output (shift x (port b)) n 0=output x n (head b) := by
  have p : sample (shift x (port b)) 0 n=sample x (head b) n := by
    funext j
    dsimp only [sample]
    rw [movingTag]
    split
    · rfl
    unfold remote shift
    congr 1
    unfold port
    omega
  rw [output,output,p,movingTag]

structure Contact (x : Row) (n v : Nat) : Prop where
  first : Duplex.Wait x 0 (pause (octet v))
  latch : stage (run x (pause (octet v))) 0 7=(!digit (v/2))
  switch : let y := run x (pause (octet v))
           Duplex.Wait y 1 (again (stage y 0 7))
  restore : Return x 0 (finish (octet v))
  label : tag (run x (finish (octet v))) 0=octet v
  value : output (run x (finish (octet v))) n 0=v%modulus n

theorem atContact {x : Row} {n a b : Nat} (h : Loaded x n a b) :
    Contact (focus x b) n (a+b) := by
  have w := h.runSpec
  constructor
  · rw [focus,movingWait,Nat.add_zero]
    exact w.first
  · rw [focus,shifted,movingStage]
    exact w.saved
  · dsimp only
    rw [focus,shifted,movingWait,movingStage]
    exact w.second
  · rw [focus,movingReturn]
    exact w.eighth
  · rw [focus,shifted,movingTag,←run_add]
    exact w.label
  rw [focus,shifted,movingValue,←run_add]
  exact w.value

theorem compute {x : Row} {n a b : Nat} (h : Seed x n a b) :
    First x (delay n a b) ∧ Contact (focus x (delay n a b)) n (a+b) := by
  rw [coincide]
  exact ⟨h.triggered,atContact h.loaded⟩

end Rule30.WriteChain.Forge
