import Rule30.TrackQuorumBankTrace
import Rule30.TrackLyricWestProbeCM

/-! One physical column into the diagonal meter. The second input to
the meter is supplied from a growing integer on the receiver side.
The receiver's observable input is always exactly site zero. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def still : Path := fun _ => 0
def sample (x : Row) : Stream := fun t => run x t 0
def restore (p : CTS.Program) (f : Stream) (t : Nat) : Probe.Pair :=
  (f t,(state p still f t).testBit 0)

def alarm (p : CTS.Program) (f : Stream) := Probe.alarm p (restore p f)
def reports (p : CTS.Program) (x : Row) := ∃t,alarm p (sample x) t

theorem fixedPath : Forward still := fun _ => Nat.le_refl 0

theorem pair (p : CTS.Program) (w : Word) :
    restore p (sample ((Queue.code p).row w))=Probe.trace p w := by
  funext t
  exact Prod.ext rfl (raw p w fixedPath t 0)

theorem usage (p : CTS.Program) (w : Word) (t : Nat) :
    state p still (sample ((Queue.code p).row w)) t<2^((Queue.data p).length+1+t) :=
  space p w fixedPath t

theorem back {f g : Stream} {t : Nat} (p : CTS.Program) (h : ∀u,u<t → f u=g u) :
    (restore p f t).2=(restore p g t).2 := by
  rw [restore,restore,previous p still h]

theorem aligned (p : CTS.Program) (w : Word) (t : Nat) :
    alarm p (sample ((Queue.code p).row w)) t ↔ Probe.alarm p (Probe.trace p w) t := by
  rw [alarm,pair]

theorem actual {P v : Word} {t : Nat} (h :
    alarm (Shape.table P) (sample ((Queue.code (Shape.table P)).row (true::v))) t) :
    ∃k,opening (Shape.table P) (true::v) k t ∧ line (Shape.table P) (true::v) k=[] :=
  Probe.actual ((aligned ..).mp h)

theorem unique (p : CTS.Program) (w : Word) {t u : Nat}
    (a : alarm p (sample ((Queue.code p).row w)) t)
    (b : alarm p (sample ((Queue.code p).row w)) u) : t=u :=
  Probe.unique ((aligned ..).mp a) ((aligned ..).mp b)

theorem transferred (p : CTS.Program) (w : Word) :
    reports p ((Queue.code p).row w) ↔ Probe.reports p ((Queue.code p).row w) :=
  exists_congr (aligned p w)

theorem universal (P w : Word) (h : ∃v,w=true::v) :
    let p := Shape.table P
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  (transferred ..).trans (Probe.universal P w h)

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (transferred Fixed.source _).trans (Probe.fixed p s)

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (transferred Twin.Fixed.program _).trans (Probe.twin p s)

end Rule30.TrackQuorum.Bank
