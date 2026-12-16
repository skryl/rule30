import Rule30.TrackQuorumDuetFamily
import Rule30.TrackQuorumDuetPath

/-! A fixed raw word on one predetermined path for the unedited
Twin.Fixed universal Queue. No query to the input, a phase register,
or a clock symbol occurs in the two-tick recognition predicate. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin
open TrackPairRead (fits stopWord)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : CTS.Program} (f : Family p)

theorem planned (j : Nat) (h : Word) (g : fits (CTS.initial p (f.tape j)) h)
    (k : Nat) (l : f.rank j≤k) :
    let z := pack j h k
    hit f (row p (f.tape j)) (due f z-1) := by
  obtain ⟨a,b,c⟩ := unpacked j h k
  have r : ready f (pack j h k) := by rw [ready,a,c];omega
  have t := late f (pack j h k)
  obtain ⟨e,d⟩ := canonical f _ r
  dsimp only
  rw [report,Nat.sub_add_cancel (by omega)]
  exact ⟨d,by rw [e,a],by rw [e,b];exact g⟩

theorem anytime (j cut : Nat) :
    (∃u,cut<u ∧ hit f (row p (f.tape j)) u) ↔
      Halts CTS.next CTS.halted (CTS.initial p (f.tape j)) := by
  rw [←stopWord]
  constructor
  · rintro ⟨u,_,a⟩
    exact ⟨_,((report f j u).mp a).2.2⟩
  rintro ⟨h,g⟩
  let k := f.rank j+cut
  have a := late f (pack j h k)
  have b := (unpacked j h k).2.2
  exact ⟨_,by unfold k at *;omega,planned f j h g k (Nat.le_add_right ..)⟩

/-- This is a function of the absolute tick alone. -/
def position := site (family Universal.program Universal.entry)

def double (x : Row) (t : Nat) :=
  run x t (position t)=true ∧ run x (t+1) (position (t+1))=true

theorem twin {m : Nat} (M : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) (cut : Nat) :
    (∃u,cut<u ∧ double (Track.Twin.Fixed.row M s) u) ↔
      Halts (Two.step M) (Two.stopped M) s :=
  (anytime (family Universal.program Universal.entry) (Universal.number M s) cut).trans
    (Track.Twin.Fixed.correct M s)

theorem cm2 (M : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Track.Twin.Fixed.row (Two.CM.program M) (Two.CM.start M s)
    (∃t,cut<t ∧ run x t (position t)=true ∧ run x (t+1) (position (t+1))=true) ↔
      Two.CM.Terminates M s :=
  (twin (Two.CM.program M) (Two.CM.start M s) cut).trans
    ((Two.CM.correct M s).trans (Two.CM.partialRun M s))

end Rule30.TrackQuorum.Duet
