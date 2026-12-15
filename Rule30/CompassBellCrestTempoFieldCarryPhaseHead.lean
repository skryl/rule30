import Rule30.CompassBellCrestTempoFieldCarryPhaseTouch

/-! The readout uses the same five sites within a seven-site
interval for every data command and for the terminal probe. Neither
the position nor the readout receives a selector or a head bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def spot (w u : Word) := Carry.start (deck w)-1181*↑(leading w u).length
def showCommand (r : Bool × Bool × Bool) :=
  (phase r.2.1 + (if r.1 then 3 else 0),some r.2.2)
def read (x : Row) (j : Int) := showCommand (sense x j)
def head (s : Entry) := (s.phase.val,s.tape.head?)
def printout (s : Entry) : Word :=
  if s.tape.head?=some true then program.rules s.phase else []
def mark (x : Row) (j : Int) := read x j=(7,some true)

theorem distance (w u : Word) (v : List Card) (h : deck w=leading w u++v) :
    spot w u=slot (deck w).length v := by
  rw [spot,Carry.start,slot,slot,h,List.length_append]
  omega

theorem dataTouch (u v : Word) (b : Bool) :
    let w := u++b::v
    Touch (seed w) (deck w).length (stamp w (command w u)) (spot w u)
      (remaining v) false (parity u) b := by
  let w := u++b::v
  refine ⟨distance _ _ _ (decompose u v b),time (leading w u),hits u v b,?_,?_⟩
  · unfold w; rw [decompose,List.length_append,List.length_cons]
    unfold time
    omega
  have h := Ready.prefix (leading w u) (dataReady u v b)
  rw [led] at h
  exact h

theorem lastTouch (w : Word) :
    Touch (seed w) (deck w).length (stamp w (probe w)) (spot w w)
      [] true (parity w) true := by
  refine ⟨distance _ _ _ (endDeck w),time (leading w w),sentinel w,?_,?_⟩
  · rw [endDeck,List.length_append]
    simp only [time,List.length_cons,List.length_nil]
    omega
  have h := Ready.prefix (leading w w) (endReady w)
  rw [led] at h
  exact h

theorem interpret (w : Word) (i : Nat) (j : Int) (q a b : Bool) (v : List Card)
    (h : Touch (seed w) (deck w).length (stamp w i) j v q a b) :
    sense (scene w i) j=(q,a,(job q b).fresh) := by
  have g := (h.response false).1
  rw [Bool.xor_false] at g
  exact g

theorem dataRead (u v : Word) (b : Bool) :
    let w := u++b::v
    let i := command w u
    let j := spot w u
    let s := go (start w) i
    read (scene w i) j=head s ∧
    printout s=hs (quantity (sense (scene w i) j).2.1 (sense (scene w i) j).2.2) := by
  dsimp only
  rw [(prefixPath u (b::v)).1,read,interpret _ _ _ _ _ _ _ (dataTouch u v b)]
  rw [entry,chunks]
  cases parity u <;> cases b <;> exact ⟨rfl,rfl⟩

theorem lastRead (w : Word) :
    let i := probe w
    let j := spot w w
    let s := go (start w) i
    read (scene w i) j=head s ∧
    (mark (scene w i) j ↔ target.marked s) := by
  dsimp only
  rw [(checkPath w).1,testTerminal,mark,read,interpret _ _ _ _ _ _ _ (lastTouch w)]
  rw [terminal]
  cases parity w
  · exact ⟨rfl,iff_of_false (by decide) (by decide)⟩
  exact ⟨rfl,iff_of_true rfl rfl⟩

theorem editsData (u v : Word) (b e : Bool) :
    let w := u++b::v
    read (pulseAt (seed w) (stamp w (command w u)) (spot w u) e) (spot w u)=
      (phase (parity u^^e),some b) := by
  dsimp only
  rw [read,((dataTouch u v b).response e).1]
  rfl

theorem editsProbe (w : Word) (e : Bool) :
    read (pulseAt (seed w) (stamp w (probe w)) (spot w w) e) (spot w w)=
      (phase (parity w^^e)+3,some true) := by
  rw [read,((lastTouch w).response e).1]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
