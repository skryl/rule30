import Rule30.ForwardLoomCycleFinishB

/-! An occupied command activates the stored bit with a phase
correction depending only on frame parity. A blank command costs
the same 54 ticks and preserves the physical bit. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def returnPath (d : Bool) := hide++narrow++openUp++returnTo d
def hold := returnPath false
def tail (o c : Bool) := if c then cross++finish o else hold++hold
def frame (o c : Bool) := returnPath (o && c)++tail o c
def ready (o q c : Bool) := if c then latched q else home (q ^^ o)

theorem conceal (p : Bool) : Walk (home p) hide (closed p) := by
  cases p
  · exact passBHide
  exact passAHide

theorem cover (p : Bool) : Walk (closed p) narrow (hollow p) := by
  cases p
  · exact passBHollow
  exact passAHollow

theorem restore (p : Bool) : Walk (hollow p) openUp (returning p) := by
  cases p
  · exact passBReturn
  exact passAReturn

theorem reach (p : Bool) : Walk (home p) (hide++narrow++openUp) (returning p) :=
  Walk.join (Walk.join (conceal p) (cover p)) (restore p)

theorem remember (p : Bool) : Walk (home p) hold (home p) := by
  apply Walk.join (reach p)
  cases p
  · exact passBPutB
  exact passAPutB

theorem same (p : Bool) : Walk (home p) hold (latched p) := by
  have f : ∀i∈home p,i∈latched p := by cases p <;> decide +kernel
  intro x g
  have h := remember p g
  exact ⟨h.1,f _ h.2⟩

theorem swap (p : Bool) : Walk (home p) (returnPath true) (latched (!p)) := by
  apply Walk.join (reach p)
  cases p
  · exact passBPutA
  exact passAPutA

theorem arrive (o q c : Bool) :
    Walk (home (q ^^ o)) (returnPath (o && c)) (ready o q c) := by
  cases c
  · cases o <;> exact remember _
  cases o <;> cases q
  · exact same false
  · exact same true
  · exact swap true
  exact swap false

theorem present (q : Bool) : Walk (latched q) cross (observed q) := by
  cases q
  · exact passBCross
  exact passACross

theorem continueOn (o : Bool) : Walk (observed true) (finish o) (home o) := by
  cases o
  · exact passFinishB
  exact passFinishA

theorem renew {q c : Bool} (o : Bool) (g : hit q c=false) :
    Walk (ready o q c) (tail o c) (home (turn q c ^^ (!o))) := by
  cases c
  · rw [show (turn q false ^^ (!o))=(q ^^ o) by cases q <;> cases o <;> rfl]
    exact Walk.join (remember _) (remember _)
  cases q
  · contradiction
  rw [show (turn true true ^^ (!o))=o by cases o <;> rfl]
  exact Walk.join (present true) (continueOn o)

theorem stepFrame {q c : Bool} (o : Bool) (g : hit q c=false) :
    Walk (home (q ^^ o)) (Cycle.frame o c) (home (turn q c ^^ (!o))) :=
  Walk.join (arrive o q c) (renew o g)

theorem rhythmReturn (d : Bool) : Rhythm (returnPath d) :=
  next (next (next (rhythm _) (rhythm _)) (rhythm _)) (rhythm _)

theorem rhythmTail (o c : Bool) : Rhythm (tail o c) := by
  cases c
  · exact next (rhythmReturn _) (rhythmReturn _)
  exact next (rhythm _) (rhythm _)

theorem rhythmFrame (o c : Bool) : Rhythm (Cycle.frame o c) :=
  next (rhythmReturn _) (rhythmTail o c)

theorem size (o c : Bool) : (Cycle.frame o c).length=54 := by
  cases o <;> cases c <;> rfl

theorem sizeReturn (d : Bool) : (returnPath d).length=18 := rfl

theorem sizeTail (o c : Bool) : (tail o c).length=36 := by
  cases o <;> cases c <;> rfl

end Rule30.ForwardLoom.Cycle
