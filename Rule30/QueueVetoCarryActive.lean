import Rule30.QueueVetoRekeyResult

/-! The two stationary Vane outcomes provide the same perpetual
phase alternation. The first later phase already suffices to
exclude every exact moving period, even a short one. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

variable {x : Row} {b : Bool} {d n t p R : Nat}

theorem active (h : Xnor.Returned x b) : Cycle.Active (run x 1034844) 1048576 := by
  refine ⟨by decide,?_,?_⟩
  · intro i a
    rw [←run_add]
    exact ((Xnor.loop h 1).base i a).trans ((Xnor.loop h 0).base i a).symm
  intro n
  have f := (Xnor.loop h n).word
  have u := (Xnor.loop h (n+1)).word
  rw [Vane.flip (n+1),Nat.mul_succ,←Nat.add_assoc] at u
  let s := Vane.remembered b
  let j := Octet.probe (Vane.phase (n+1)) s s
  obtain ⟨a,c,r,l⟩ := Octet.apart (Vane.phase (n+1)) s s
  change j<12 at r
  refine ⟨↑j,by omega,by omega,?_⟩
  have k := f j (by unfold s at a;omega)
  have m := u j (by unfold s at c;omega)
  rw [Int.zero_add] at k m
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact fun e => l (k.trans (e.trans m.symm))

theorem stored (h : Chorus.Fits (run x d)) : Cycle.Active (run x (d+1+1034844)) 1048576 := by
  rw [run_add,run]
  exact active (Chorus.landing h)

def localRow (x : Row) (a : Int) := frame (Beam.east x (-a)) 1

theorem translated (x : Row) (a j : Int) (u : Nat) :
    frame (localRow x a) u j=frame x (1+u) (j+a) := by
  rw [localRow,←Ruler.add,frame,Beam.translate,frame]
  congr 1;omega

theorem advance {a l : Int} (h : ∀i≥l,frame (localRow x a) p i=localRow x a i) (t : Nat) :
    ∀j≥l+a+↑(1+t:Nat),frame (run x (1+t)) p j=run x (1+t) j := by
  intro j b
  have z := Ruler.same h t (j-a-↑(1+t:Nat)) (by omega)
  rw [←Ruler.add,translated,translated,frame,frame,show 1+(p+t)=1+t+p by omega] at z
  rw [frame,←run_add]
  rw [show j-a-↑(1+t:Nat)+a+↑(1+t+p:Nat)=j+↑p by omega,
    show j-a-↑(1+t:Nat)+a+↑(1+t:Nat)=j by omega] at z
  exact z

def margin (p R : Nat) := p*(2*R/p+1)

theorem marginBounds (v : 0<p) (R : Nat) : 2*R≤margin p R ∧ margin p R≤2*R+p := by
  have a := Nat.div_add_mod (2*R) p
  have b := Nat.mod_lt (2*R) v
  rw [margin,Nat.mul_succ]
  omega

def cut (a : Int) (t p R : Nat) : Int := -↑p-4*↑R-a-↑(1+t:Nat)

theorem noPeriod (h : Cycle.Active (run x (1+t)) R) (v : 0<p) (a : Int) :
    ¬∀i≥cut a t p R,frame (localRow x a) p i=localRow x a i := by
  intro r
  obtain ⟨c,e⟩ := marginBounds v R
  apply Cycle.cannotReturn h c
  intro i l
  exact Cycle.returns p (advance r t) _ i (by unfold cut;omega)

end Rule30.QueueVeto.Carry
