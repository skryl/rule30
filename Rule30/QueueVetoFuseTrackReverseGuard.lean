import Rule30.QueueVetoFuseTrackReverseField

/-! The sharper inverse speed forces a substantially wider
eastern continuation than the initial eleven-cell test. -/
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
namespace Reverse
open Queue.Flare (bit)


variable {x y : Row} {a p r : Int} {t : Nat}

theorem earlier (h : Base x a p) (l : ∀ i>r,frame y t i=x i) (w : 0<t) :
    ∀ i>r,23*↑t+79<3*(a-i) →
      y i=bit (p-40*↑t+(i-a)) := by
  let v : Row := fun i => x (i-↑t)
  have u : ∀ i>r+↑t,v i=run y t i := by
    intro i g
    rw [show v i=x (i-↑t) from rfl,←l (i-↑t) (by omega),frame,Int.sub_add_cancel]
  let z := repair y t (r+↑t) v
  have b : Base (run z t) (a+↑t) p := by
    rw [show run z t=v from (restore u).1]
    intro i e
    rw [show v i=x (i-↑t) from rfl,h _ (by omega),show i-↑t-a=i-(a+↑t) by omega]
  obtain ⟨c,q,f,d⟩ := speed b w
  have g := Phase.agree f (Queue.Flare.Back.past b)
  intro i e l
  have k := (restore u).2 0 (Nat.zero_le _) i (by omega)
  rw [run,run] at k
  exact k.symm.trans ((f _ (by omega)).trans (same (by omega)))

variable {P v : Word} {c : Clock} {j n k : Nat} {e : Encoding}

open Phase (Contact point epoch)

theorem wide (h : Contact P v c j n k) :
    ∀ i,point c j n k<i → i≤point c j n k+70 →
      run c.x (epoch c j n k) i=bit (85+(i-point c j n k)) := by
  obtain ⟨e,u,b⟩ := h.prepared
  have g := Phase.initial u h.western
  have l := Boundary.returnAt c _ _ (Boundary.phased (k:=k) h.ageAt)
  have d := h.aligned
  unfold Phase.Aligned at d
  rw [Nat.mul_add c.P,←epoch] at d
  unfold Phase.Deep at b
  have m : 5≤c.E := by rw [h.age0,age];simp
  have z : 5≤c.P*c.E := Nat.le_trans m (Nat.le_mul_of_pos_left _ c.positive)
  intro i f s
  unfold point at f s ⊢
  have a := earlier g l (by omega) (i-↑(epoch c j n k)) (by omega) (by omega)
  rw [Clock.row,frame,←epoch,Int.sub_add_cancel] at a
  rw [a];exact same (by omega)

end Reverse
end Rule30.QueueVeto.FuseTrack
