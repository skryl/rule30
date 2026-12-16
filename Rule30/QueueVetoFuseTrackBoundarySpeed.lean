import Rule30.QueueVetoFuseTrackBoundaryCode

/-! Western survival. On any run against arbitrary eastern data,
the unaltered Flare half retreats at most (t+6)/2 cells in t
ordinary ticks. The finite certificate assigns one small integer
to each phase. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Boundary
open Queue.Flare (bit)

def weight (p : Int) : Int :=
  ↑(((0x32026420310314204203153142042131531426431315310204253153102642031532020420315320204203153142642131531420421015314204213153142042531531020420315:Nat)
    >>> (4*(p%143).toNat))%16)

def move (p : Int) : Bool := !bit (p-1)
def loss (p : Int) := Queue.Flare.back (move p)

set_option maxHeartbeats 1000000 in
theorem localBound : ∀ j : Fin 143,
    let p : Int := ↑j.val
    0≤weight p ∧ weight p≤6 ∧
      2*loss p+weight (p+39-loss p)≤1+weight p := by
  decide +kernel

theorem weightBound (p : Int) :
    0≤weight p ∧ weight p≤6 ∧
      2*loss p+weight (p+39-loss p)≤1+weight p := by
  let i : Fin 143 := ⟨(p%143).toNat,by omega⟩
  let k : Int := ↑i.val
  have q : k=p%143 := by dsimp [i,k];omega
  have g := localBound i
  change 0≤weight k ∧ weight k≤6 ∧ 2*loss k+weight (k+39-loss k)≤1+weight k at g
  have e : loss k=loss p := by
    rw [loss,loss,move,move,Queue.Flare.same (i:=k-1) (j:=p-1) (by omega)]
  have w {a b : Int} (h : a%143=b%143) : weight a=weight b := by rw [weight,weight,h]
  rw [e,w (a:=k) (b:=p) (by omega),
    w (a:=k+39-loss p) (b:=p+39-loss p) (by omega)] at g
  exact g

variable {x : Row} {a p : Int}

theorem survival (h : Base x a p) (t : Nat) :
    ∃ b q,Base (run x t) b q ∧ 2*(a-b)+weight q≤↑t+weight p := by
  induction t with
  | zero => exact ⟨a,p,h,by omega⟩
  | succ t ih =>
    obtain ⟨b,q,f,g⟩ := ih
    have z := f.next (d:=move q) (by
      unfold move
      cases bit (q-1) <;> simp)
    refine ⟨b-loss q,q+39-loss q,z,?_⟩
    have u := (weightBound q).2.2
    omega

theorem speed (h : Base x a p) (t : Nat) :
    ∃ b q,Base (run x t) b q ∧ 2*(a-b)≤↑t+6 := by
  obtain ⟨b,q,f,g⟩ := survival h t
  have u := (weightBound p).2.1
  have v := (weightBound q).1
  exact ⟨b,q,f,by omega⟩

end Boundary
end Rule30.QueueVeto.FuseTrack
