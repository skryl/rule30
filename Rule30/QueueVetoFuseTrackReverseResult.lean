import Rule30.QueueVetoFuseTrackReverseGuard

/-! The deep-contact condition is inconsistent on every compiled
Track input. The local eleven-site receiver remains valid. -/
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


open Phase (Contact point epoch)

def branch (b : Bool) := if b then hot else cold

theorem first : ∀ b : Bool,
    let f := panel (branch b)
    f.p=124 ∧ f.n≤71 ∧ credit (branch b)=46 ∧
    ∀ j : Fin 71,j.val<f.n →
      f.u.testBit j.val=(if j.val=0 then b else bit (85+↑j.val)) := by
  decide +kernel

variable {x : Row} {s p a : Int} {t : Nat}

theorem enter (h : Base x s 124)
    (g : ∀ i,s<i → i≤s+70 → x i=bit (85+(i-s))) :
    Fits x s (panel (branch (x s))) := by
  obtain ⟨q,f,_,d⟩ := first (x s)
  intro i u
  rw [Queue.Flare.Rim.model,q]
  split
  · exact h _ (by omega)
  rw [d ⟨(i-s).toNat,by omega⟩ (by dsimp;omega)]
  dsimp only
  split
  · rw [show i=s by omega]
  rw [g _ (by omega) (by omega),show (↑(i-s).toNat:Int)=i-s by omega]

theorem ceiling (f : Base x a p) (h : Base (run x t) s 124)
    (g : ∀ i,s<i → i≤s+70 → run x t i=bit (85+(i-s))) :
    a+↑t≤s+4 ∧ 26*↑t≤3*(s-a)+58 := by
  have k := limit (enter h g) f
  have b := (first (run x t s)).2.2.1
  omega

theorem impossible {P v : Word} {c : Clock} {j n k : Nat} :
    ¬Contact P v c j n k := by
  intro h
  obtain ⟨e,u,b⟩ := h.prepared
  have z := ceiling (Phase.initial u h.western) h.western (wide h)
  unfold Phase.Deep at b
  unfold point at z
  omega

end Reverse
end Rule30.QueueVeto.FuseTrack
