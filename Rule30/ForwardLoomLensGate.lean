import Rule30.ForwardLoomLensRate

/-! The selected receiver has a single fixed instruction. Its
clock is dilated. All high cells use exactly the launch rank of
the chronological input. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom
open ForwardLoom.Lens (mount)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (elapsed state)
open Balance (Station)
open Escort (Gate)
open Scale (detector)

variable (n : Nat) (b : Bool)

def gate : Gate where
  work := [some true]
  limit := 0
  ref := panel n
  address := address n
  age := baseAge n

def station : Station where
  toGate := gate n
  reserve := (gate n).ticks
  fits := Nat.le_refl _

def clock := mount (station n) (dyadic n) (select n) (launch 0 (raw n b))
def start := (station n).start (entry n b)
def edit := (station n).edited (entry n b)
def code := ForwardLoom.Lens.encode (fun N => station (scale N)) (fun N => select (scale N))
  (Glass.right program)

theorem encoded : code.row (raw n b)=start n b := by
  rw [code,ForwardLoom.Lens.encoded]
  · rw [length,recovery];rfl
  rw [length,recovery]
  exact ForwardLoom.Lens.origin ..

theorem period : (clock n b).P=2^28*rate n := by
  change (panel n).P*rate n=_
  rw [dyadic]

theorem duration : (station n).ticks=2^28*rate n*age n := by
  change (panel n).P*(rate n*age n)=_
  rw [dyadic,Nat.mul_assoc]

theorem loaded : (clock n b).Loaded program :=
  (ForwardLoom.Lens.header (station n) (dyadic n) (select n) _ _).trans
    (Glass.literal program phaseFlag (index n))

theorem moving (i : Nat) (h : Focus.Path.live program (raw n b) (i+1)) :
    let c := clock n b
    let u := elapsed program (raw n b) i
    let s := state program (raw n b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ k,c.RawMove (Rotor.Front.Pair.Compass.Queue.Fast.shape program) (c.row u) k ↔ k=t) ∧
        u+t=elapsed program (raw n b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded n b) rfl h

theorem selected :
    (clock n b).tap (address n+1)=(station n).ray :=
  ForwardLoom.Lens.selected (station n) (dyadic n) (select n) _

theorem actual :
    let c := clock n b
    let t := (station n).ticks
    let r := (station n).point
    c.x=start n b ∧ c.tap (address n+1)+↑t=r ∧
    run c.x t r=c.row (age n) (c.tap (address n+1)) ∧
    (∀u≤t+t,¬detector.fires (run c.x u)) := by
  have a : (clock n b).tap (address n+1)+↑(station n).ticks=(station n).point := by
    rw [selected,Station.ray,Int.sub_add_cancel]
  have u : (clock n b).x=start n b :=
    (ForwardLoom.Lens.contact (station n) (dyadic n) (select n) (launch 0 (raw n b))).2.1
  refine ⟨u,a,?_,?_⟩
  · rw [Clock.row,Ruler.frame,period,←duration,a]
  intro v l
  rw [u]
  exact (station n).quiet ((station n).source (entry n b)) l

theorem single (i : Int) :
    edit n b i≠run (start n b) (station n).ticks i ↔ i=(station n).point :=
  Station.changed ..

theorem received : (station n).sample (entry n b)=b := pulse n b

theorem literal : (station n).sense=true := sense n

theorem pin : run (start n b) (station n).ticks (station n).point=b := by
  rw [start,Station.contact,received]

theorem answer : (station n).answer (entry n b)=b := by
  rw [Gate.answer,literal,received];simp

theorem result : detector.eventually (start n b) ↔ b=true := by
  rw [start,Station.heard,answer]
  change ForwardLoom.Weave.score [some true] b≠0 ↔ _
  cases b <;> decide

theorem intervention : detector.eventually (edit n b) ↔ b=false := by
  rw [edit,Station.reversed,answer]
  change ForwardLoom.Weave.score [some true] (!b)≠0 ↔ _
  cases b <;> decide

theorem detects :
    detector.eventually (code.row (raw n b)) ↔ Reaches (CTS.initial program (raw n b)) := by
  rw [encoded,result,source]

end Rule30.SparseTag.Ratio.Lens
