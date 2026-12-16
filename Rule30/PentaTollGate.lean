import Rule30.PentaTollPeriod
import Rule30.PentaSpliceSignalAction

/-! The actual splice occupies five of the available 785 turns.
Two maps implement the interface and the requested continuation.
The padding consists of 76 identity maps. -/
namespace Rule30.Penta.Toll.Gate
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held packet Device)
open Routing.Op (Pins)
open Rule30.Penta.Splice (state)
open Rule30.Penta.Splice.Signal (before after read tag wire loadMap)
set_option Elab.async false
variable {x y : Row} {a : Five.State} {b : Bool} {s : Option Bool} {k : Nat}

abbrev Action := Option Bool → Option Bool
def phase (s : Option Bool) := before false s
def arm (b : Bool) (a : Five.State) := if a=2 then before b none else a
def fold (f : Action) (a : Five.State) := phase (f (Splice.Signal.read a))
def go (f : Action) (b : Bool) (s : Option Bool) := f (tag s (wire b s))
def pad := Device.stream (fun _ : Unit => id) (List.replicate 76 ())
def tail (y : Row) := Dense.load pad.tape y
def output (f : Action) (y : Row) := loadMap (fold f) (tail y)
def port (f : Action) (b : Bool) (y : Row) := Splice.Signal.deck b (output f y)
def mount (f : Action) (b : Bool) (y : Row) := loadMap (arm b) (port f b y)

theorem atTwo (s : Option Bool) : phase s=2 ↔ s=none := by
  rcases s with _|(_|_) <;> decide

theorem armPhase (b : Bool) (s : Option Bool) : arm b (phase s)=before b s := by
  rcases s with _|(_|_) <;> rfl

theorem folded (f : Action) (s : Option Bool) : fold f (after s)=phase (f s) := by
  rcases s with _|(_|_) <;> rfl

theorem padCost : pad.tape.length=760 :=
  (Device.trajectory (fun _ : Unit => id) (List.replicate 76 ()) 0).1

theorem unchanged (a : Five.State) : pad.action a=a := by
  have h (w : List Unit) : w.foldl (fun u _ => u) a=a := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact (Device.trajectory (fun _ : Unit => id) (List.replicate 76 ()) a).2.trans (h _)

theorem protectedMap (f : Five.State → Five.State) (g : Pins x k y) :
    Pins (loadMap f x) (190+k) (loadMap f y) := by
  have h := Dense.pins (Device.map f).safe g
  rw [show (Device.map f).tape.length=10 from Device.cost_map f] at h
  exact h

theorem splicePins (b : Bool) (g : Pins x k y) :
    Pins (Splice.Signal.deck b x) (92+k) (Splice.Signal.deck b y) := by
  have v : (Splice.Signal.tail b).all Dense.safe=true := by
    have u := Splice.Signal.guarded b false
    rw [Splice.Signal.keys,List.all_cons,Bool.and_eq_true] at u
    exact u.2
  have t := Dense.pins v g
  have q : Pins (Splice.Signal.short b x) (18+(57+k)) (Splice.Signal.short b y) :=
    Routing.Op.preserve (Splice.Signal.guard b) t
  have z : Pins (Splice.Signal.west b x) (73+k) (Splice.Signal.west b y) :=
    fun j l r => q (j-2) (by omega) (by omega)
  rw [show 92+k=19+(73+k) by omega]
  exact Routing.Op.preserve (Dense.shielded (q:=Five.code b)
    ((show ∀v : Bool,Dense.safe (Five.code v)=true by decide +kernel) b)) z

def slot (f : Action) (b : Bool) : Slot where
  load := mount f b
  guard := by
    intro r v n h
    have t := Dense.pins pad.safe h
    rw [padCost] at t
    rw [show 14912+n=190+(92+(190+(19*760+n))) by omega]
    exact protectedMap _ (splicePins _ (protectedMap _ t))

end Rule30.Penta.Toll.Gate
