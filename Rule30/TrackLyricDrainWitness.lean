import Rule30.TrackLyricWatchQueue
import Rule30.TrackLyricEchoDrain
import Rule30.TrackLyricHorizon

/-! One explicit finite raw bit suffices to refute universal delivery
for the literal zero-letter prefix on this FIFO. The bit itself is a
simulation observation, deliberately left as the only hypothesis. -/
namespace Rule30.TrackLyric.DrainWitness
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Fifo
open DoubleRelay.Bobbin
open Sender (patch zeroTape)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1300

def reference := Drain.install.row (patch (zeroTape 37098) [])
def observed := run reference 593396 168=true
def row (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word) :=
  (Bridge.install aux).row (Sender.input p s)

variable (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)

theorem contact : run reference 593396 168=pickup (row p s aux) 1 := by
  change run reference 593396 168=run (row p s aux) 593396 168
  apply light_cone
  intro j _ u
  by_cases e : j<8
  · rw [reference,row,Bridge.install,Release.mountRow,Drain.built,Drain.built,
      Controller.row,Controller.row,if_pos e,if_pos e]
  have a : Sender.East reference (zeroTape 37098) [] := Drain.east _
  exact Sender.agreeEast (Sender.leading p s (n:=37098) (by decide))
    a (Bridge.literal aux _) j (by omega) (by rw [Sender.zeros];omega)

theorem early (h : observed) : release (row p s aux) 0 :=
  (released _ _).mpr ⟨fun _ b => by omega,(contact p s aux).symm.trans h⟩

theorem startup (h : observed) :
    queue (row p s aux) 2=[false] ∧ queue (row p s aux) 3=[] ∧
      ∀k,k<3 → queue (row p s aux) k≠[] :=
  ⟨(drained _ (early p s aux h)).1,Bridge.emptyAt (n:=0) (x:=row p s aux) (early p s aux h)⟩

theorem train (h : observed) (t : Nat) :
    run (row p s aux) t (Watch.atTick t)=true ↔ ∃n,t=1642420+524288*n := by
  obtain ⟨_,q,e⟩ := startup p s aux h
  unfold row at q e ⊢
  rw [Bridge.install,Release.mountRow] at q e ⊢
  exact Watch.first _ q e t

theorem trace (h : observed) :
    let x := row p s aux
    Sparse.probe x 1643379 ∧ (∀t,t<1643379 → ¬Sparse.probe x t) ∧
      Sweep.hit x 1642420 ∧ (∀t,t<1642420 → ¬Sweep.hit x t) := by
  have z := early p s aux h
  rw [row,Bridge.install,Release.mountRow] at z ⊢
  exact Bridge.first (patch (Sender.input p s) (aux (Sender.input p s))) (n:=0) z

theorem echoes (h : observed) (warm : Nat) :
    ∀cut : Nat,∃t,cut≤t ∧ run (row p s aux) t (EchoDrain.pin warm t)=true := by
  have q := (startup p s aux h).2.1
  rw [row,Bridge.install,Release.mountRow] at q ⊢
  exact (EchoDrain.oneCell _ warm).mpr ⟨3,q⟩

theorem impossible (h : observed) (l : ¬Two.CM.Terminates p s) :
    ¬Bridge.Delivery Track.Latch.Fixed.program (Sender.input p s) (row p s aux) := by
  intro z
  exact l ((Watch.cm2 p s aux z 0).mp ⟨1642420,by decide,
    (train p s aux h _).mpr ⟨0,rfl⟩⟩)

theorem counterexample (h : observed) :
    ¬Bridge.Delivery Track.Latch.Fixed.program (Sender.input Two.CM.example3 ⟨0,0,0⟩)
      (row Two.CM.example3 ⟨0,0,0⟩ aux) :=
  impossible _ _ aux h (fun a => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 0).mp a))

end Rule30.TrackLyric.DrainWitness
