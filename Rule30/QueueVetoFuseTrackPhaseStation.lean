import Rule30.QueueVetoFuseTrackPhaseReport

/-! The receiving site can be fixed at zero before the run.
The same phase convention works for all echo times and ranks. -/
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
namespace Phase
open Queue.Flare (bit)


private theorem unique : ∀ k : Fin 143,
    (∀ i : Fin 5,bit (↑k.val+↑i.val)=bit (24+↑i.val)) → k.val=24 := by
  decide +kernel

theorem agree {x : Row} {a b p q : Int} (f : Base x a p) (g : Base x b q) :
    (p-a)%143=(q-b)%143 := by
  let r := min a b-148+(24-(p-a+min a b-148))%143
  let k : Fin 143 := ⟨((q-b+r)%143).toNat,by omega⟩
  have z : (↑k.val:Int)=(q-b+r)%143 := by dsimp [k];omega
  have d : k.val=24 := by
    apply unique
    intro i
    have w : bit (q+(r+↑i.val-b))=bit (p+(r+↑i.val-a)) := by
      rw [←f _ (by unfold r;omega),←g _ (by unfold r;omega)]
    exact (same (by omega)).trans (w.trans (same (by unfold r;omega)))
  unfold r at z;omega

variable {c : Clock} {j n k : Nat} {e : Encoding} {w v : Word}

def Starts (x : Row) := ∃ a,Base x a (1+a)

theorem station {x : Row} {s : Int} {t : Nat} (b : Starts x)
    (g : Base (run x t) s 124) (f : 19≤s) :
    ∃ m,0<m ∧ listen s m=0 := by
  obtain ⟨a,h⟩ := b
  have l := agree h (Queue.Flare.Back.past g)
  refine ⟨((s-6)/13).toNat,by omega,?_⟩
  unfold listen;omega

def heard (x : Row) (s : Int) := ∃ t,FuseLine.pulse x s t

theorem signal (u : c.x=e.row w) (a : c.E+n=age j v)
    (b : Deep c j (e.start w)) (d : Aligned c j n k)
    (h : Base (run c.x (epoch c j n k)) (point c j n k) 124)
    (l : Starts c.x) (f : 19≤point c j n k) :
    heard (run c.x (epoch c j n k)) 0 ↔ v.headD true=true := by
  obtain ⟨m,r,z⟩ := station l h f
  obtain ⟨g,y⟩ := guard u a b d h
  rw [←z]
  constructor
  · rintro ⟨t,ht⟩
    cases e : v.headD true
    · exact False.elim (quiet g (y.trans e) m t ht)
    rfl
  intro e
  exact ⟨_,(report g (y.trans e) r).1.1⟩

end Phase
end Rule30.QueueVeto.FuseTrack
