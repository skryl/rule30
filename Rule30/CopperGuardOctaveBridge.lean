import Rule30.CopperGuardOctaveLimit
import Rule30.QuickJumpData
/-! A nine-tick bridge from a travelling Seven signal. The same
boundary accepts either carrier and either value of the first
differing cell. At the end, the site immediately right of the
station literally holds the chosen bit. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false
open Quick (Agree Ready)
open Quick.Seven
open Quick.Seven.Jump (front time)
open Quick.Decade (packed rewind)
namespace Flight


def toggle (v : Bool) (z : Nat) := z ^^^ (if v then 32 else 0)

def cmd (s : Bool) : Quick.Decade.Schedule := fun i =>
  ((if s then 0x1f7 else (0x1d5:Nat)).testBit i,false)

def wire (s : Bool) (z : Nat) := Quick.Decade.word z (cmd s) 9
def sample (s : Bool) (z : Nat) := Quick.Decade.word z (cmd s) 10

theorem schedule : ∀s : Bool,
    (cmd s 0).1=true ∧ (cmd s 9)=(false,false) ∧
    (∀i : Fin 9, ((cmd s i.val).1 || (cmd s (i.val+1)).1)=true) := by
  decide +kernel

private theorem table : ∀p s v : Bool,
    let z := toggle v (front p)
    (∀i : Fin 9,
      let q := cmd s i.val
      (q.1 || (Quick.Decade.word z (cmd s) i.val).testBit 0)=(q.1 || q.2)) ∧
    (wire s z).testBit 0=(Jump.read s p ^^ v) ∧
    ((Jump.read s p ^^ v)=false → Ready (sample s z)) := by
  decide +kernel

variable {x : Nat} {p : Bool}

theorem bridge (h : Agree x (front p) 25) (s v : Bool) :
    Quick.Decade.Accepts (toggle v x) (cmd s) 9 ∧
    (wire s (toggle v x)).testBit 0=(Jump.read s p ^^ v) ∧
    ((Jump.read s p ^^ v)=false → Ready (sample s (toggle v x))) := by
  obtain ⟨a,b,c⟩ := table p s v
  have f (i : Nat) (hi : i≤10) :
      Agree (Quick.Decade.word (toggle v x) (cmd s) i)
        (Quick.Decade.word (toggle v (front p)) (cmd s) i) 3 := by
    apply Quick.Decade.agree
    intro j hj
    simp only [toggle,Nat.testBit_xor,h j (by omega)]
  refine ⟨?_,(f 9 (by omega) 0 (by decide)).trans b,?_⟩
  · intro i hi
    rw [Quick.Decade.Matches,f i (by omega) 0 (by decide)]
    exact a ⟨i,hi⟩
  · intro e
    have u := f 10 (by omega)
    rw [Ready,sample,u 0 (by decide),u 1 (by decide),u 2 (by decide)]
    exact c e

def socket (s : Bool) := rewind (Quick.Decade.ground 0) (cmd s) 0 10

theorem rebase (s : Bool) :
    socket s=rewind (Quick.Decade.ground 9) (cmd s) 0 9 := by
  have z : Quick.Decade.pull (Quick.Decade.ground 0) (cmd s 9)=Quick.Decade.ground 9 := by
    rw [(schedule s).2.1]
    exact Quick.Decade.restore 9
  unfold socket
  simp only [Quick.Decade.rewind]
  rw [show 0+1+1+1+1+1+1+1+1+1=9 by decide,z]

theorem pins (h : Agree x (front p) 25) (s v : Bool) :
    (∀i<10,run (packed (socket s) (toggle v x)) i 0=(cmd s i).1) ∧
    run (packed (socket s) (toggle v x)) 9=packed (Quick.Decade.ground 9) (wire s (toggle v x)) := by
  rw [rebase]
  have a := (bridge h s v).1
  refine ⟨?_,a.final _⟩
  intro i hi
  by_cases y : i<9
  · exact a.pin _ _ y
  rw [show i=9 by omega,show run (packed _ _) 9=packed (Quick.Decade.ground 9) (wire s (toggle v x)) from a.final _,
    (schedule s).2.1]
  rfl


end Flight

end Rule30.Copper.GuardOctave
