import Rule30.FlareBobbinElevenVisit

/-! The upper receiver opens on its second sample at absolute time 49 and trips at 1292. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def gateBit (i : Nat) := decide (i=0)
def dataBit (i : Nat) := decide (i≠0 ∧ i<114)

private theorem verified : Resend.scan gateBit dataBit 0 115 (high 1 11)=true := by
  decide +kernel

variable (n : Nat)

theorem track (l : i≤114) :
    Resend.sample (upper n 1 11) (site (n+1)) i (gateBit i) (dataBit i) := by
  have q := Resend.checked (rest n 1 11).ready.armed (highTop n 1 11) verified i (by omega)
  rwa [Nat.zero_add] at q

theorem flight :
    opened (upper n 1 11) (site (n+1)) 1 ∧
    Port.firstDouble (upper n 1 11) (site (n+1)) 114 ∧
    Port.firstPulse (upper n 1 11) (site (n+1)) 1263 := by
  have d : Port.firstDouble (upper n 1 11) (site (n+1)) 114 := by
    have p := track n (i:=114) (by decide)
    refine ⟨⟨p.2.1,p.2.2⟩,?_⟩
    intro i l h
    have v := track n (i:=i) (by omega)
    by_cases e : i=0
    · subst i; exact Bool.false_ne_true (h.1.symm.trans v.2.1)
    have w := v.2.2.symm.trans h.2
    rw [dataBit,decide_eq_true (And.intro e l)] at w;contradiction
  have f := (rest n 1 11).start d
  rw [show 11*114+9=1263 from rfl] at f
  exact ⟨(track n (i:=1) (by decide)).2.1,d,f⟩

theorem spatial : first (board n 1 11) (1349+26*n) :=
  Two.spatial n 1 11 ((classified 1 11).mpr (by decide +kernel))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
