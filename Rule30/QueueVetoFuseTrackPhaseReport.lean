import Rule30.QueueVetoFuseTrackPhaseAlign

/-! At any downstream receiver in the correct residue class,
a high gives a first temporal 010 from the contact onward and
a low gives silence forever. -/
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

open FuseLine (First pulse)
open Queue.Flare.Mill.Socket (bare)

variable {x : Row} {s : Int} {t m : Nat}

def listen (s : Int) (m : Nat) := s-6-13*↑m
def wait (m : Nat) := 17+26*m
def background (m t : Nat) := bit (118-13*↑m+39*↑t)

theorem clean (h : Face x s) (b : x s=true) (l : 0<m) (u : t+5<wait m) :
    run x t (listen s m)=background m t := by
  unfold wait at u
  unfold listen background
  by_cases g : t<17
  · rw [(Queue.Flare.Cut.baseRun h.1 t) _ (by omega)]
    exact same (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 17≤t by omega)
  rw [run_add,FuseLine.clean (high h b) (n:=m) (by omega),FuseLine.background]
  exact same (by omega)

theorem noPulse (l : 2≤t)
    (a : background m (t-2)=false) (b : background m (t-1)=true)
    (c : background m t=false) : False := by
  let d := 5+7*m
  have v (u : Nat) : run bare (u+d) (FuseLine.place 0)=background m u := by
    rw [FuseLine.background,background]
    exact same (by unfold d;omega)
  apply FuseLine.quiet 0 (t+d)
  rw [pulse,show t+d-2=t-2+d by omega,show t+d-1=t-1+d by omega,v,v,v]
  exact ⟨by omega,a,b,c⟩

theorem report (h : Face x s) (b : x s=true) (l : 0<m) :
    First x (listen s m) (wait m) ∧
      FuseLine.live (run x (wait m)) (listen s m) := by
  have z := high h b
  refine ⟨FuseLine.endFirst (by unfold wait;omega) ?_ ?_,?_⟩
  · rintro t u ⟨a,c,d,e⟩
    rw [clean h b l (by omega)] at c d
    rw [clean h b l u] at e
    exact noPulse a c d e
  · intro i
    have f := FuseLine.repeatBit z l i
    rw [←run_add,show 17+(26*m-5+i.val)=wait m-5+i.val by unfold wait;omega] at f
    exact f
  rw [wait,run_add]
  exact FuseLine.renew z m

theorem quiet (h : Face x s) (b : x s=false) (m t : Nat) :
    ¬pulse x (listen s m) t := by
  have d (v : Nat) : run x v (listen s m)=background m v := by
    rw [shielded h b v _ (by unfold listen;omega),background]
    exact same (by unfold listen;omega)
  rintro ⟨l,u,v,w⟩
  rw [d] at u v w
  exact noPulse l u v w

end Phase
end Rule30.QueueVeto.FuseTrack
