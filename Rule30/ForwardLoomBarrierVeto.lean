import Rule30.ForwardLoomBarrierSplice

/-! An intervention after the first contact. At the genuinely
marked launch, changing the head tap alone erases every high
parse. The autonomous alarm still arrives. -/
namespace Rule30.SparseTag.Posting
open ForwardLoom
open Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Offset (raw)

variable (d m n : Nat) (b : Bool) {i : Nat}

def published := run (start d m n b) (station d m n).ticks
def launchRow (k : Nat) := run (start d m n b) (Record.stamp (raw (d+1) m n b) k)
def veto (k : Nat) : Row := fun j =>
  if j=markSite d m n b k then !(launchRow d m n b k j) else launchRow d m n b k j

theorem vetoSingle (i : Nat) (j : Int) :
    veto d m n b i j≠launchRow d m n b i j ↔ j=markSite d m n b i := by
  unfold veto
  split <;> simp_all

theorem unstoppable (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i)
    {y : Row} (f : ∀j,j<fence d m n → y j=launchRow d m n b i j) :
    detector.eventually y := by
  let w := raw (d+1) m n b
  let t := (station d m n).ticks
  let z := Record.stamp w i
  have l : t<z := timely d m n b h
  have e : run (published d m n b) (z-t)=launchRow d m n b i := by
    unfold published launchRow
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
  have u := trace d m n b
  have g : detector.eventually (published d m n b) := by
    obtain ⟨v,k⟩ := u.sound.mpr ⟨i,h⟩
    have x : z≤v := Nat.le_of_not_lt fun q => u.clear a v q k
    refine ⟨v-t,?_⟩
    rw [published,←run_add,Nat.add_sub_of_le (by change t≤v;omega)]
    exact k
  apply (Barrier.continuation (x:=published d m n b) (u:=z-t) (B:=fence d m n)
    ((station d m n).installed (entry d m n b)) (Int.le_refl _) (by omega)
    (by rw [e];exact f) ?_).mpr g
  intro v q
  rw [published,←run_add]
  exact u.clear a (t+v) (by change _<z;omega)

theorem vetoAlarm (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    detector.eventually (veto d m n b i) := by
  apply unstoppable d m n b h a
  intro j l
  exact Classical.byContradiction fun q =>
    (Int.ne_of_lt (Int.lt_of_lt_of_le l (across d m n b h a))) ((vetoSingle ..).mp q)

end Rule30.SparseTag.Posting
