import Rule30.DoubleTapePentRadixSeven

/-! Each of the seven stages occupies 102 commands. The last
78 commands seal the return. The entire western control depends
only on the appendant. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first shift)
open Toggle (gate routeIn)
open Ivy.Fifo (Word)

def stage (ks : Code) (y : Row) := load ks (gate y)
def three (ks : Code) (y : Row) := stage ks (stage carryCode (stage carryCode y))
def close (y : Row) := load exitCode y
def outputTape (v : Word) (y : Row) := three (mergeCode (Queue.input v)) (close y)
def branchTape (v : Word) (y : Row) := stage (enableCode v) (outputTape v y)
def payload (v : Word) (y : Row) := three enterCode (branchTape v y)
def raised (v : Word) (i : Value) := shift i (enable v i)

theorem forward (s : Map) :
    Path 102 (accepted s) (accepted (fun i => rotate (s i))) (stage carryCode) :=
  Path.advance _ carry_cost s first (fun i => carry_act (s i))

theorem serial (p : Labels) (s : Map) (ks : Code) (len : cost ks=84)
    (act : ∀i,apply ks (p i)=entry (routeIn first (s i))) :
    Path 306 p (accepted s) (three ks) := by
  have h : Path 102 p (accepted (fun i => rotate (s i))) (stage ks) :=
    Path.advance _ len s first act
  have z := (h.join (forward _)).join (forward _)
  have e : (fun i => rotate (rotate (rotate (s i))))=s :=
    funext fun i => (rotated _).2.2
  rw [e] at z
  exact z

theorem readPath : Path 306 entering (accepted id) (three enterCode) :=
  serial entering id _ enter_cost enter_act

theorem enablePath (v : Word) :
    Path 102 (accepted id) (accepted (raised v)) (stage (enableCode v)) :=
  Path.advance _ (enable_cost v) id (enable v) (enable_act v)

theorem writePath (v : Word) :
    Path 306 (accepted (raised v)) (accepted (update v)) (three (mergeCode (Queue.input v))) := by
  apply serial _ _ _ (merge_cost _)
  intro i
  rw [accepted,merge_act,raised,assembled,update_eq]

theorem closePath (s : Map) : Path 78 (accepted s) (leaving s) close :=
  Path.code _ exit_cost (fun i => exit_act (s i))

theorem checked (v : Word) : Path 792 entering (leaving (update v)) (payload v) :=
  ((readPath.join (enablePath v)).join (writePath v)).join (closePath _)

def control (v : Word) : Control := ⟨payload v,update v,checked v⟩
def Round (x : Row) (i : Value) (v : Word) (y : Row) :=
  Station.Round x i (control v) y

end Rule30.HiddenTile.Holly.Home.Radix.Seven
