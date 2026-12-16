import Rule30.MovingReelBobbinClock

/-!
A legal companion omits the left block. At the generation when
the left block has become 3333, one stationary bit distinguishes the
complete physical rows. Its switch decides every later detector tick
by changing the row to the other legal continuation.
-/
namespace Rule30.MovingReel.Peel
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (digits tree stops escaped readTags decode)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth (replace)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Rotor.Front.Pair.Compass.Growth.Counter
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)

def single (j : Nat) := load (rightTags j)
def simple (j : Nat) := State.mk 0 (digits (right j))
def other (j n : Nat) := read (single j) (stamp (single j) (2+n))

theorem straight (j n : Nat) :
    turns (simple (j+n)) n=simple j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.add_comm n 1,turns.add]
    change turns (turn (simple (j+n+1))) n=_
    rw [show turn (simple (j+n+1))=simple (j+n) from (decode _).1,ih]

theorem branch {j n : Nat} (a : n≤j) : other j n=simple (j-n) := by
  have h : turns (scan 0 (single j)) 2=simple j := readTags (right j)
  rw [other,ForwardLoom.Bobbin.Fifo.exact,turns.add,h]
  simpa only [Nat.sub_add_cancel a] using straight (j-n) n

theorem singleStops (j : Nat) : stops (single j) := by
  rw [Depth.stops,halt]
  refine ⟨2+j+1,?_⟩
  have h := branch (Nat.le_refl j)
  rw [other,Nat.sub_self,ForwardLoom.Bobbin.Fifo.exact] at h
  rw [turns,h]
  rfl

theorem singleFirst (j : Nat) :
    detector.fires (run (Race.upper j) (286*j+26)) ∧
    ∀t<286*j+26,¬detector.fires (run (Race.upper j) t) :=
  ⟨(Stop.fires _).mpr (Race.arrival j).1,
    fun t h q=>(Race.arrival j).2 t h ((Stop.fires _).mp q)⟩

variable {i j : Nat}

/-- The two actual compressed queues agree except for four leading
3s. Their next write phases are four and zero. -/
theorem diverge (h : i<j) :
    queue i j i=pre [3,3,3,3] (other j i) ∧
    queue i j (i+1)=⟨4,escaped (right (j-i-1))⟩ ∧
    other j (i+1)=simple (j-i-1) := by
  have a := (reads (Nat.le_refl i) (Nat.le_of_lt h)).1
  rw [Nat.sub_self] at a
  refine ⟨by rw [a,branch (Nat.le_of_lt h)];rfl,?_,?_⟩
  · rw [generation] at a ⊢
    rw [turns,a]
    have z := escape (j-i-1)
    rw [show j-i-1+1=j-i by omega] at z
    exact z
  rw [branch h,Nat.sub_sub]

theorem switched (h : i<j) :
    let u := run (Race.upper j) (Race.change i)
    let s := run (Race.seed i j) (Race.change i)
    u 11=false ∧ s 11=true ∧ s=replace u 11 true ∧ u=replace s 11 false := by
  have e : run (Race.seed i j) (Race.change i)=
      replace (run (Race.upper j) (Race.change i)) 11 true := by
    funext k
    by_cases a : 11<k
    · rw [replace,if_neg (by omega),Race.above _ _ _ (by unfold Race.right;omega)]
    rw [Race.beneath h (Nat.le_refl _) (by omega),(Race.under i).1,Race.stopRow,
      replace,replace,Race.before _ _ (by unfold Race.head Race.change;omega)]
    split
    · rfl
    rw [Race.ether,Race.periodic]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold Race.change;omega)
  have f : run (Race.upper j) (Race.change i) 11=false := by
    have z := (Race.reset h).1
    rw [e,replace,if_pos rfl] at z
    exact Bool.eq_false_iff.mpr (Ne.symm z)
  refine ⟨f,by rw [e];rfl,e,?_⟩
  funext k
  by_cases a : k=11
  · rw [a,replace,if_pos rfl,f]
  rw [e,replace,if_neg a,replace,if_neg a]

def waitAfter (i j : Nat) := 286*(j-i-1)+257

theorem release (h : i<j) :
    let s := run (Race.seed i j) (Race.change i)
    let opening := replace s 11 false
    (¬detector.eventually s) ∧ detector.fires (run opening (waitAfter i j)) ∧
    (∀t<waitAfter i j,¬detector.fires (run opening t)) ∧
    (∀t,run opening t=run (Race.upper j) (Race.change i+t)) := by
  dsimp only
  rw [←(switched h).2.2.2]
  have w : Race.change i+waitAfter i j=286*j+26 := by
    unfold Race.change waitAfter
    omega
  refine ⟨?_,by rw [←run_add,w];exact (singleFirst j).1,?_,fun t=>(run_add _ _ _).symm⟩
  · rintro ⟨t,g⟩
    rw [←run_add] at g
    exact Race.quiet h ⟨_,g⟩
  intro t l
  rw [←run_add]
  exact (singleFirst j).2 _ (by omega)

end Rule30.MovingReel.Peel
