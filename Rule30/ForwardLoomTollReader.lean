import Rule30.ForwardLoomTollSchedule

/-! The raw Queue trajectory and the genuine or extraneous
full-word candidate at the contact. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state live)

variable {d : Nat} {u v : Bits} (h : Sieve.Fits d u v) (b : Bool)

theorem reports (j : Nat) :
    (reader h b).RawReport (shape Sieve.program) 22 j 0 ↔
      Sieve.Mark (Sieve.At (Sieve.beginAt d u v b) j) :=
  ((reader h b).rawMarkedStep (p:=Sieve.target) (literal h b)
    ((reader h b).start (entry h b)) j).symm

theorem moving {j : Nat} (a : live Sieve.program (Sieve.raw d u v b) (j+1)) :
    let q := reader h b
    let t := elapsed Sieve.program (Sieve.raw d u v b) j
    let z := state Sieve.program (Sieve.raw d u v b) j
    q.State z t ∧ q.parse (q.row t) (3*j) z.tape=true ∧
      ∃ k,0<k ∧ (∀ r,q.RawMove (shape Sieve.program) (q.row t) r ↔ r=k) ∧
        t+k=elapsed Sieve.program (Sieve.raw d u v b) (j+1) ∧ q.State (CTS.next z) (t+k) :=
  Focus.Path.move (literal h b) (entry h b) a

theorem epochAt : (reader h true).E+Sieve.age d u v=
    launch (Sieve.address d) Sieve.payload := Sieve.arrival h

theorem candidate :
    let q := reader h true
    let r := q.row (Sieve.age d u v)
    (∀ j w,q.parse r j w=true ↔ j=Sieve.address d ∧ w=Sieve.payload) ∧
    q.Mark 24 22 r ∧ r (q.tap (Sieve.address d+1))=true := by
  have e := (reader h true).parsed (epochAt h)
  refine ⟨e,⟨Sieve.address d,_,Sieve.phaseSlot d,(e _ Sieve.payload).mpr ⟨rfl,rfl⟩⟩,?_⟩
  exact ((plan h true).contact (Sieve.age d u v) rfl).trans (sample h true)

theorem generated (z : u.count true=v.count true) {j : Nat} (l : j≤d) :
    let q := reader h true
    let w := Sieve.raw d u v true
    let k := Sieve.size d+(Sieve.work d-Sieve.work j)
    let a := elapsed Sieve.program w k
    let tape := Sieve.train (3^j) (2^j) true
    state Sieve.program w k=Sieve.atPhase 0 tape ∧ q.parse (q.row a) (3*k) tape=true := by
  have f := (Sieve.generated h z l).1
  have g := (Sieve.firstMarked h (b:=true) ⟨rfl,z⟩).2.2.2.2
  have r : live Sieve.program (Sieve.raw d u v true)
      (Sieve.size d+(Sieve.work d-Sieve.work j)+1) := by
    intro i hi;apply g;unfold Sieve.index;omega
  have e := (moving h true r).2.1
  rw [f] at e
  exact ⟨f,e⟩

def viewed := fun i : Int =>
  initialEdit h b (Sieve.time d u v) (i+↑(Sieve.time d u v))

private theorem contrast (q : Clock) (j t a : Nat) (l : t=q.P*a) :
    Rightmost (fun i => Alder.change q.x t (q.tap j+↑t) t (i+↑t))
      (q.row a) (q.tap j) := by
  rw [Clock.row,←l,Alder.change,if_neg (by omega),Nat.sub_self,run]
  constructor
  · dsimp only
    rw [Ruler.frame,Mast.flip,if_pos rfl]
    simp
  intro i hi
  dsimp only
  rw [Ruler.frame,Mast.flip,if_neg (by omega)]

theorem erased : ¬(reader h true).Mark 24 22 (viewed h true) := by
  have z := contrast (reader h true) (Sieve.address d+1)
    (Sieve.time d u v) (Sieve.age d u v) (duration h true)
  unfold viewed
  rw [call,←location h true,←actual h true]
  exact Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork.noMark
    (v:=List.replicate 21 false++Sieve.token .U++Sieve.token .C)
    (epochAt h) z _ _

end Rule30.ForwardLoom.Toll
