import Rule30.CompassGrowthCounterStoredClockSwitch

/-!
Explicit finite crops witnessing the ordinary and perturbed stream
contracts. The crop radius is only a support bound. Adding arbitrary
padding on any tick preserves the observer guarantees.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock

def translate (s : Crop) (d : Nat) : Crop :=
  ⟨shift s.data d,s.radius+d⟩

theorem translated {s : Nat → Crop} {x : Row} (h : Stream s x) (d : Nat) :
    Stream (fun t => translate (s t) d) (shift x d) := by
  intro t
  rw [shifted]
  refine ⟨?_,?_⟩
  · exact congrArg (fun z => shift z d) (h t).1
  intro i a
  change i< -↑((s t).radius+d:Nat) ∨ ↑((s t).radius+d:Nat)<i at a
  exact (h t).2 (i-↑d) (by omega)

def interrupt (w : Pulse.Word) (n : Nat) (b : Bool) (i : Nat) : Crop :=
  let t := tickAt w n
  if i<t then sample (start w) i
  else translate (sample (write (visit w n) b) (i-t)) t

variable {k : Nat} (p : Program k) (c : State k)

theorem built (n : Nat) (b : Bool) :
    Interrupt (interrupt (input p c) n b) (input p c) n b := by
  let w := input p c
  let u := state (start w) n
  let v := visit w n
  let t := tickAt w n
  have a : Live p (source p c n) u := by
    unfold u w
    rw [started]
    exact ((installed p c).trajectory n).1
  have f : Scale.Fresh.Ready (write v b).data (-↑(write v b).bound) := by
    change Scale.Fresh.Ready (set u b).data (-↑(set u b).bound)
    rw [a.setBit]
    exact Holds.set_ready a _
  have e : v.data=Ruler.frame (code.row w) t := (loop p c n).1
  constructor
  · intro i l
    rw [interrupt,if_pos l]
    exact loaded p c i
  change Stream (after (interrupt w n b) t) (replace (run (code.row w) t) (port v+↑t) b)
  rw [edit_site e b]
  intro i
  change Covers (interrupt w n b (t+i)) _
  rw [interrupt,if_neg (show ¬t+i<tickAt w n by unfold t;omega),Nat.add_sub_cancel_left]
  exact translated (stream f) t i

theorem record {s : Nat → Crop} (a : Stream s (code.row (input p c))) (n : Nat) :
    let t := tickAt (input p c) n
    let z := align (s t)
    let d := source p c n
    remaining s 1 t=0 ∧ report z=⟨k,p,d⟩ ∧ bit z=expected p d ∧
      (fire s 1 t=true ↔ Two.stopped p d) := by
  have g : Live p c (start (input p c)) := by rw [started];exact installed p c
  have e : Top (code.row (input p c)) := by rw [prepare];exact upper p c
  have u : (start (input p c)).data=Ruler.frame (code.row (input p c)) 0 :=
    (Ruler.origin _).symm
  let t := tickAt (input p c) n
  have f : remaining s 1 t=0 :=
    (due g a.motion e u t).mpr ⟨n,by simp [t,tickAt,date]⟩
  have z := read_at g a.motion e u n
  rw [date,Nat.zero_add] at z
  refine ⟨f,z.1,z.2.1,?_⟩
  dsimp only
  change fire s 1 t=true ↔ _
  rw [fire,f]
  exact z.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
