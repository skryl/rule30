import Rule30.CompassBellCrestTempoFieldCarryClavePacket

/-! Apply the unmodified Siren compiler to the growing eight-phase source. The reserved marker is absent on every input, including inputs with runs of ones. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def target : Rule30.Plan.Target where
  prog := program
  mark := ⟨5,by decide⟩
  width := 16
  expands := by decide
  fits := by intro i; change (rule i.val).length≤16;rw [rule];repeat' first | decide | split

def input (w : Word) := (false::w).flatMap writer
def compiled (w : Word) := Siren.start target (input w)
def event (w : Word) (j : Nat) := turn w j+5
def start (w : Word) (j : Nat) := 8*turn w j+32
def contact (w : Word) (j : Nat) := start w j+33

variable {w : Word} {i j t : Nat}

theorem marking (x : Entry) : target.marked x ↔ marked x :=
  and_congr_left' ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

theorem fresh (w : Word) : ¬Siren.Burst (compiled w).tape := Siren.clear _

theorem pre (h : Earlier w j) :
    ∀k,k<event w j → ¬marked (go (begin w) k) := by
  intro k l p
  obtain ⟨a,rfl,b⟩ := (occurrence _ _).mp p
  rw [h a (by unfold event turn at l;omega)] at b
  contradiction

theorem firstSource (h : First w j) :
    Siren.First target (CTS.initial target.prog (input w)) (event w j) :=
  ⟨(marking _).mpr ((firstMark w j).mp h).1,fun k l a => pre h.1 k l ((marking _).mp a)⟩

theorem preTape (h : Earlier w j) (l : i≤event w j) :
    (Siren.after (compiled w) (4*i)).tape=Siren.encode (go (begin w) i).tape :=
  atStep target i (input w) (fun k a b => pre h k (by omega) ((marking _).mp b))

def tail (w : Word) (j : Nat) := (queue w j).tail.flatMap command

theorem tailSize (w : Word) (j : Nat) : (tail w j).length+8=turn w j := by
  have e := length w j
  rw [leads] at e
  change (command _++tail w j).length=_ at e
  rw [List.length_append,show (command (symbol w j)).length=8 by rfl] at e
  unfold turn makes;rw [List.length_cons];omega

theorem beforeMark (w : Word) (j : Nat) :
    (go (begin w) (event w j)).tape=symbol w j::false::false::
      (tail w j++(command false++command false)) := by
  rw [event,plus,leads,tail]
  cases symbol w j <;> simp [go,iterateSource,pop,rule,command] <;> rfl

theorem resident (w : Word) (j : Nat) :
    (go (begin w) (event w j)).tape.length=turn w j+11 := by
  rw [beforeMark]
  simp only [List.length_cons,List.length_append,show (command false).length=8 by rfl]
  have := tailSize w j
  omega

theorem firstFront (h : First w j) : arrives (compiled w) (contact w j) := by
  have k := firstPair _ _ _ (firstSource h)
  change arrives (compiled w) (4*(event w j+(go (begin w) (event w j)).tape.length)+1) at k
  rw [resident] at k
  rwa [show contact w j=4*(event w j+(turn w j+11))+1 by unfold contact start event;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
