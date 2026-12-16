import Rule30.CouplerReturnCommand

/-! Every generated return rewrites the whole script. The
trigger command is genuine both at the first selected bit and
on each later true-phase sweep. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)

theorem standing (P w : Word) (k : Nat) (h : atStep P w k≠[]) :
    live (prog P) (Weave.input w) (k+1) := by
  intro i l e
  have z (t : Nat) :
      (iterateSource CTS.next (state (prog P) (Weave.input w) i) t).tape=[] := by
    induction t with
    | zero => exact e
    | succ t ih =>
      have a : CTS.next (state (prog P) (Weave.input w) i)=
          state (prog P) (Weave.input w) i := by
        have y : (state (prog P) (Weave.input w) i).tape=[] := e
        rw [CTS.next,y]
      rw [iterateSource,a];exact ih
  apply h
  rw [atStep,state,←Nat.add_sub_of_le (by omega : i≤k),Code.plus]
  exact z (k-i)

theorem command (g : Shape P q) (v : Word) (k : Nat)
    (e : iterateSource CTS.next (begin P w) k=Weave.start (table P) (true,v))
    (a : plate v q b) : ReadsAt P w q (k+9) b := by
  obtain ⟨c,v,rfl,m⟩ := unpack a
  let y := List.replicate 6 false++Weave.input v++out P c++(if b then [] else out P false)
  obtain ⟨j,l⟩ := access P c b v
  have h : atStep P w (k+9)=b::y := by
    change (iterateSource CTS.next (begin P w) (k+9)).tape=_
    rw [Code.plus,e];exact j
  refine ⟨standing _ _ _ (by rw [h];simp),y,h,?_,?_⟩
  · have s := limit g c
    have t := limit g false
    rw [List.length_cons]
    unfold y
    rw [List.length_append,List.length_append,List.length_append,
      List.length_replicate,Weave.length,m]
    split
    · rw [List.length_nil];omega
    omega
  change (iterateSource CTS.next (begin P w) (k+10)).tape=_
  rw [Code.plus,e];exact l

theorem selected (g : Shape P q) (x : Reads w q h b) :
    ReadsAt P w q (index q h) b := by
  obtain ⟨v,e,y⟩ := ready P x
  exact command g v _ e y

def stage (P w : Word) (h n : Nat) := clock (table P) (false,w) (h+2+n)+9

theorem generated (g : Shape P q) (x : Reads w q h true) (n : Nat) :
    ReadsAt P w q (stage P w h n) true :=
  command g _ _ (repeated g x n) (steady g)

theorem growth (g : Shape P q) (x : Reads w q h true) (n : Nat) :
    stage P w h n<stage P w h (n+1) := by
  rw [stage,stage,←Nat.add_assoc,Weave.clock,table,Machine.simulated,active g x,Weave.cost]
  have y := (steady g).1
  dsimp only
  omega

end Rule30.Coupler.Return
