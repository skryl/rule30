import Rule30.TrackPrismRun

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

def Passed {P : CTS.Program} (u : Word) (s : Cursor P) (z : Nat × Int) :=
  ∃k,let q := visit u k s
     z=last u q ∧ run (input u) z.1 z.2=true ∧
       alarm u q.front q.age=true ∧ OpenTo u (probe q.front q.age) (depth u (q.front+2))

theorem terminal {u : Word} {P : CTS.Program} {s : Cursor P} {z : Nat × Int} {c : CTS.Config P}
    (g : aligned s c) (x : Report u s z) : Passed u s z := by
  induction x generalizing c with
  | here s f =>
    refine ⟨0,rfl,f,?_,(admitted g).mp f⟩
    rw [visit,g.2.2,secondGate];exact (empty g).mp f
  | next s l _ ih =>
    obtain ⟨k,y⟩ := ih (transfer g l)
    exact ⟨k+1,y⟩

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

theorem fixed :
    (∃z,Stop (Twin.Fixed.seed p c) Twin.Fixed.program z) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  (detector ..).trans (Twin.Fixed.correct p c)

theorem quiet (l : ¬Halts (Two.step p) (Two.stopped p) c) :
    let u := Twin.Fixed.seed p c
    let P := Twin.Fixed.program
    (∀z,¬Stop u P z) ∧ ∀k,let q := visit u k (start u P); done u q=false ∧ Rejects u q := by
  exact ⟨fun z v => l ((fixed p c).mp ⟨z,v⟩),
    fun k => forever (init ..) (fun x => l ((Twin.Fixed.correct p c).mp x)) k⟩

theorem reports (l : Halts (Two.step p) (Two.stopped p) c) :
    let u := Twin.Fixed.seed p c
    let P := Twin.Fixed.program
    ∃z,(∀w,Stop u P w ↔ w=z) ∧ Passed u (start u P) z := by
  obtain ⟨z,v⟩ := (fixed p c).mpr l
  exact ⟨z,fun w => ⟨fun y => unique y v,by rintro rfl;exact v⟩,terminal (init ..) v⟩

end Rule30.TrackPrism
