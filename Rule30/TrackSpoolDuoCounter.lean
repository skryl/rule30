import Rule30.TrackSpoolDuoStart

/-! For every finite two-counter program, the first physical
command doubles the array, the second tests the selected register.
The answer is a single raw Rule 30 cell. A taken zero branch has
already performed an entire two-counter instruction at this date. -/
namespace Rule30.TrackSpool.Duo.Machine
open DoubleRelay.Bobbin Weave Counter
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def startFrame := Duo.frame (Small.input s)
def tape := Duo.shown (Small.symbols n) (Small.machine p) 0 (startFrame s)
def pin := Duo.signal (Small.symbols n) (Small.machine p) 0 (startFrame s)

variable (live : ¬ Two.stopped p s)
include live

theorem first : Track.kind (Small.machine p) (Small.input s)=.localStep := by
  rw [Small.shape,Small.start,compact,Counter.encode,pack,Index.kind_array _ _ _ (positive _)]
  change (if stopping p s.pc then Track.Kind.halt else .localStep)=_
  rw [if_neg (fun h => live ((halting _ _).mp h))]

theorem checkedFrame :
    (Track.step (Small.machine p) (Small.input s)).map Small.expand=
      pack (level s+1) (checked s (level s+1)) := by
  rw [Small.step,Small.start]
  exact (grow p s (level s) (fits_compact s) live).step

theorem second :
    Track.kind (Small.machine p) (Track.step (Small.machine p) (Small.input s))=.broadcast := by
  rw [Small.shape,checkedFrame _ _ live,pack,Index.kind_array _ _ _ (positive _)]
  rfl

theorem zero : pin p s=decide (chosen (order p s.pc) s=0) := by
  have safe := (Small.correct p s).1
  have e : Track.Ready (Small.machine p) (Small.input s) := safe 0 (Small.present s)
  have g := Track.initial (Small.present s)
  have l := first p s live
  have e' := Duo.readyNext (Small.symbols n) _ (Small.nonempty p) g e
    (by rw [l];decide) safe
  rw [pin,startFrame,frame,Duo.fixedSignal _ _ (Small.nonempty _) _ g e e' l (second p s live)]
  have flag : ∀v : List (Small.Letter (Fin n)),
      v.any (Small.machine p).flag=(v.map Small.expand).any (controller p).flag := by
    intro v
    rw [List.any_map]
    rfl
  rw [flag,checkedFrame _ _ live]
  exact (Index.broadcast _ _ (checked s _) (controller p) _
    (fun i _ => firstFlag p s _ i (room s _ (fits_compact s))) (positive _)).1

theorem two :
    let P := Track.Binary.payload p
    let u := Track.Binary.word p s
    let y := CTS.initial (Track.Binary.source p) (Track.Binary.input p s)
    let k := cost P u
    let d := cost P (tape p s 1)
    tape p s 0=u ∧
    iterateSource CTS.next y k=Switch.source P (tape p s 1) ∧
    iterateSource CTS.next y (k+d)=Switch.source P (tape p s 2) :=
  Duo.startup (Small.symbols n) _ (Small.nonempty p) 0 (Small.correct p s).1
    (by rw [first p s live];decide)

def represents (w : List (Cell (Fin n))) :=
  ∃ v,(Small.symbols n).Represents (Small.machine p) v (tape p s 2) ∧ v.map Small.expand=w

theorem checkedResult :
    represents p s (Track.step (controller p) (pack (level s+1) (checked s (level s+1)))) := by
  refine ⟨_,Duo.secondState (Small.symbols n) _ (Small.nonempty p) 0 (Small.correct p s).1
    (by rw [first p s live];decide) (by rw [second p s live];decide),?_⟩
  rw [Small.step,checkedFrame _ _ live]

theorem jumpResult (h : jump (order p s.pc) s=true) :
    represents p s (Counter.encode (Two.step p s) (level s+1)) := by
  have r := checkedResult p s live
  rw [(zeroExit p s _ (room s _ (fits_compact s)) h).step,execute_eq _ _ live] at r
  exact r

theorem digitResult (h : jump (order p s.pc) s=false) :
    represents p s (pack (level s+1) (pending (order p s.pc) s (level s+1) 0)) := by
  have r := checkedResult p s live
  rw [(enter p s _ (room s _ (fits_compact s)) h).step] at r
  exact r

end Rule30.TrackSpool.Duo.Machine
