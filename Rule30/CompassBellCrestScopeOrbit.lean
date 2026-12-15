import Rule30.CompassBellCrestScopeMount

/-!
The same two continuous local detectors work with this shorter
board. Every live checkpoint also exposes a signature within
the radius of the original archive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)
open Relay (anchor capAt interval)
open Ribbon (trigger layout size Clean Fault)
open Queue.Flare

def scene (w : Word) (k : Nat) := run (board w) (286*k)
def Live (w : Word) (k : Nat) := ∀ i, Fault (layout w) i → k≤i

variable {w : Word} {i k : Nat}

theorem port (w : Word) : Queue.Flare.Port.Rest (board w) (site 0) := by
  apply Queue.Flare.Port.restOfBase
  intro j l
  change j<(9:Int)+9 at l
  rw [agrees _ _ (by unfold stop;omega)]
  have h := Ribbon.selected w 0 (Nat.zero_le _) (fun _ l => by omega)
  change Ribbon.board w j=bit (56+(j-(9+9)))
  have a : Relay.anchor 0=9 := by decide
  rw [h _ (by omega),Relay.field,a,if_neg (by omega),if_neg (by omega)]
  exact same (by omega)

theorem fired (f : Fault (layout w) i) :
    Early.First (board w) 9 (11+286*i) ∧ first (board w) (40+286*i) := by
  have q := (selected f).report (Ribbon.discrepancy f)
  refine ⟨?_,q⟩
  rw [show (9:Int)=site 0 by decide,Early.timing (port w).ready,
    show 11+286*i+11+flightTime 0=40+286*i by unfold flightTime;omega]
  exact q

theorem quiet (c : Clean (layout w)) :
    ¬trigger.eventually (board w) ∧ ¬rings (board w) := by
  have a := shielded c
  rw [trigger,show (9:Int)=site 0 by decide,Early.gate (port w).ready]
  exact ⟨a.1.silent a.2,a.1.silent a.2⟩

theorem Live.prior (h : Live w k) {l : Nat} (e : l≤k) : Live w l :=
  fun i f => Nat.le_trans e (h i f)

theorem Live.sign (h : Live w k) :
    ∃ j, Signature (scene w k) j (k=0) ∧ j+7<↑(stop w.length) := by
  have g := geometry w
  rcases Ribbon.all w with ⟨_,c⟩|⟨i,_,f⟩
  · have a := shielded c
    exact ⟨_,capSignature a.1 a.2 k,by omega⟩
  have a := pulseSignature (selected f) (Ribbon.discrepancy f) (h i f)
  have u := (interval (i-k)).1
  have v := f.inside
  have z := Ribbon.width w
  exact ⟨_,a,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
