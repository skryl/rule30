import Rule30.CouplerArchiveCross

/-! Two autonomously generated records may agree through any
requested depth. A common reader drives the first differing
stationary sample into an exact fixed alarm. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

structure Signals (x z : Row) (n t : Nat) (i : Int) : Prop where
  west : ∀j≤0,board x z n t i j=bit (235+j)
  source : ∀j : Int,0≤j → board x z n t i (j-i)=x (loc n+j)
  stations : ∀k≤count n,∀j : Int,0≤j →
    run (board x z n t i) (26*k) (position k-loc n+j-i)=station x k j
  sample : ∀u≤t,∀j : Int,-1≤j →
    run (board x z n t i) (span n+u) (j-i)=run (frame x n) u j
  first : TraceAt x n (-1) t=true →
    First (board x z n t i) 0 (total n t+(-65-2*i).toNat)
  silent : TraceAt x n (-1) t=false → ∀u,¬pulse (board x z n t i) 0 u

theorem signal (h : Shared z (frame x n) t) (g : Safe i (total n t)) :
    Signals x z n t i := by
  have q := measured h
  refine ⟨left q g,?_,?_,?_,?_,?_⟩
  · intro j l
    rw [board,view,show i+(j-i)=j by omega,preserved _ _ _ _ l]
  · intro k l j d
    rw [board,view_run,view,show i+(position k-loc n+j-i)=position k-loc n+j by omega,
      earlier _ _ l d]
  · intro u l j d
    rw [board,view_run,view,show i+(j-i)=j by omega,continuous h l d]
  · intro a
    rw [a] at q
    have z' := ring q g
    exact ⟨(Vault.listener _).mpr z'.1,fun _ l y=>z'.2 _ l ((Vault.listener _).mp y)⟩
  intro a u v
  rw [a] at q
  exact quiet q g _ ((Vault.listener _).mp v)

theorem east (l : 50≤loc n+j) : board (Triple.start a b c) z n t i (j-i)=false := by
  rw [board,view,show i+(j-i)=j by omega,blank _ _ l]

theorem present (x z : Row) (n t : Nat) (i j : Int) :
    run (board x z n t i) (span n) (j-i)=mount (reader z t) (frame x n) j := by
  rw [board,view_run,view,show i+(j-i)=j by omega,(started ..).1]

theorem arbitrary (a b c : Bool) (k w : Nat) :
    ∃r s t,k≤r ∧ r<s ∧ s≤k+11*2^w ∧ w<t ∧ t≤horizon (-1) (s-r) ∧
      let x := Triple.start a b c
      let z := frame x r
      let i := ear r s t
      let A := board x z r t i
      let B := board x z s t i
      Signals x z r t i ∧ Signals x z s t i ∧
      (∀j : Int,j<↑w → run A (span r) (j-i)=run B (span s) (j-i)) ∧
      (∀u<t,run A (span r+u) (-1-i)=run B (span s+u) (-1-i)) ∧
      run A (span r+t) (-1-i)≠run B (span s+t) (-1-i) ∧
      (alarm A ↔ ¬alarm B) := by
  obtain ⟨r,s,t,l,o,v,g,h,q,d,f⟩ := distant (literal a b c) k w
  have u := signal (self _ _) (safe g t).1 (x:=Triple.start a b c) (n:=r)
  have y := signal f.1 (safe g t).2
  refine ⟨r,s,t,l,o,v,q,d,u,y,?_,?_,?_,crossed f g⟩
  · intro j m
    rw [present,present,mount,mount,h _ m]
  · intro j m
    rw [u.sample _ (by omega) _ (by omega),y.sample _ (by omega) _ (by omega),f.1.2 _ m]
  rw [u.sample _ (by omega) _ (by omega),y.sample _ (by omega) _ (by omega)]
  exact f.2

end Rule30.Coupler.Archive.Socket
