import Rule30.TrackQuorumDates
import Rule30.TrackPairReadResult

/-! Replace both moving pictures by a finite list of sample dates
on one ray. The requested pattern is uniformly all zeros. -/
namespace Rule30.TrackQuorum.Phase
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open DoubleRelay.Bobbin.Track
open TrackPairRead (observe delay written)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def plan (q : Panel) (j : Nat) := dates q (j+2) (2^j)
def probe (q : Panel) (x : Row) (j : Nat) :=
  ∀d∈plan q j,run x (q.P*d) (q.tap (j+2)+↑(q.P*d))=false

theorem limit (q : Panel) (j : Nat) :
    (plan q j).length≤j+3 ∧ ∀d∈plan q j,d<2^(j+3) :=
  size q (j+2) (2^j)

theorem residue (s j : Nat) :
    s%cycle (j+2)=2^j ↔ ∃m,s=2^j*(8*m+1) := by
  have a : cycle (j+2)=2^j*8 := Nat.pow_add 2 j 3
  have b := Nat.two_pow_pos j
  constructor
  · intro h
    have g := Nat.mod_add_div s (cycle (j+2))
    rw [h] at g
    refine ⟨s/cycle (j+2),?_⟩
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←a]
    omega
  rintro ⟨m,e⟩
  rw [e,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←a,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (by rw [a];omega)]

theorem physical (q : Panel) (s j : Nat) :
    probe q (q.stream s) j ↔ quiet q (j+2) s (plan q j) := by
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  change q.after (q.stream s) d (q.tap (j+2))=false ↔ _
  rw [q.clock]
  rfl

theorem arbitrary (q : Panel) (j s : Nat) :
    probe q (q.stream s) j ↔ observe q (q.stream s) j=(true,false) := by
  have a : 2^j<cycle (j+2) := by
    rw [cycle,Nat.pow_add 2 j 3];have := Nat.two_pow_pos j;omega
  rw [physical,plan,date q _ _ _ a,residue,TrackPairRead.arbitrary]

def trial (p : CTS.Program) (x : Row) (h : Word) :=
  (written p h).length≤h.length ∧
    probe (panel p) ((panel p).after x (delay h (written p h))) (3*h.length)

theorem equivalent (p : CTS.Program) (w h : Word) :
    trial p ((Queue.code p).row w) h ↔ TrackPairRead.trial p ((Queue.code p).row w) h := by
  rw [trial,TrackPairRead.trial,Queue.encoded,Queue.install,Queue.Panel.deck,
    (panel p).clock,arbitrary]

theorem result (p : CTS.Program) (w : Word) :
    (∃h,trial p ((Queue.code p).row w) h) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  (exists_congr (equivalent p w)).trans (TrackPairRead.result p w)

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃h,trial Fixed.source X h) ↔ Two.CM.Terminates p c :=
  (exists_congr (equivalent Fixed.source (Fixed.input (Two.CM.program p) (Two.CM.start p c)))).trans
    (TrackPairRead.cm2 p c)

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃h,trial Twin.Fixed.program X h) ↔ Two.CM.Terminates p c :=
  (exists_congr (equivalent Twin.Fixed.program (Twin.Fixed.seed (Two.CM.program p)
    (Two.CM.start p c)))).trans (TrackPairRead.twinCM p c)

end Rule30.TrackQuorum.Phase
