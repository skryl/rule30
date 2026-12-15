import Rule30.ForwardLoomPocketInput

/-! A finite encoding on the period-143 and zero backgrounds.
The first input bit selects the available room for one extra command. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000

def rig (a : Bool) : Mount := ⟨medium,3,period,duration a,stop a⟩

def bank (a : Bool) := Mount.encode (fun _ => rig a) (fun _ => 0) 5

def full : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := Flare.site 0
  data w := ((bank (w.headD false)).data w)

def atTick (w : Word) := duration (w.headD false)
def code := Near.trim full atTick

theorem room : Focus.origin medium 5 := by
  refine ⟨seedTail.1,?_⟩
  rw [medium,resetX]
  exact fun i hi => Focus.blank _ _ seedTail _ _ hi

theorem blank : ∀k,full.right.read k=false := by
  intro k
  change Watched.code.right.read k=false
  simp [Watched.code,Period.read]

theorem loadedReset {c : Clock} {p : CTS.Program} (h : c.Loaded p) (n : Nat) :
    (reset c n).Loaded p :=
  Focus.agedLoaded c n h

theorem loadedMedium : medium.Loaded program :=
  loadedReset (Focus.literal program) 3238

theorem width (a : Bool) : (rig a).width 5- Near.saved (duration a)=
    if a then 29153 else 1838 := by
  have e : medium.tap (rank (stop a))=port (stop a) :=
    location _ (by cases a <;> decide)
  simp only [Mount.width,Mount.shift,rig,ray,geometry,e]
  cases a <;> decide +kernel


theorem size (a b : Bool) : (code.data [a,b]).length=if a then 29153 else 1838 := by
  have f : (full.data [a,b]).length=(rig a).width 5 := List.length_ofFn
  rw [code,Near.lengthOfTrim,Near.last,f,←width]
  change (Flare.site 0+↑((rig a).width 5)-↑(Near.saved (duration a))-Flare.site 0).toNat=_
  omega

private theorem agree (x y : Encoding) (w : Word) (l : x.left=y.left)
    (r : x.right=y.right) (s : x.start w=y.start w) (d : x.data w=y.data w) :
    x.row w=y.row w := by
  funext i
  unfold Encoding.row
  rw [l,r,s,d]

theorem physical (a b : Bool) :
    full.row [a,b]=(rig a).physical (launch 0 [a,b]) := by
  have e : full.row [a,b]=(bank a).row [a,b] :=
    agree _ _ _ rfl rfl rfl rfl
  rw [e]
  have h := Mount.encoded 5 (fun _ => rig a) (fun _ => 0) [a,b] room
  simp only [Lens.factor,Nat.mul_zero,Nat.add_zero,Nat.one_mul] at h
  exact h

theorem opening (a b : Bool) : Gate (full.row [a,b]) (duration a) := by
  rw [physical]
  exact (rig a).opening _

theorem layout (a b : Bool) :
    code.row [a,b]=Near.slide (duration a) (full.row [a,b]) :=
  Near.compact blank (show atTick [a,b]=duration a from rfl) (Near.activate _ (opening a b))

theorem contact (a b : Bool) :
    run (full.row [a,b]) (duration a) (probe (duration a))=(!b) := by
  rw [physical]
  exact ((rig a).contact (launch 0 [a,b]) (u:=amount a) rfl).trans (answer a b)

end Rule30.ForwardLoom.Spark.Pocket
