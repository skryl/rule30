import Rule30.MovingReelWitness

/-! Preserve the result of the first actual stationary Rule 110
step without showing a defect. At release, show nine consecutive
defects for a zero answer and none for a one. Both runs then clear. -/
namespace Rule30.MovingReel
open CyclicScan

def save (v : Bool) : Register := datum (v,false)
def showBit (v : Bool) : Register := datum (v,!v)

def maskStep (z : Twin.Bits) : Twin.Bits := (!(!z.1 && z.2),false)
def openStep (z : Twin.Bits) : Twin.Bits := (!(!z.1 && z.2),!z.1 && z.2)
def copyStep (z : Twin.Bits) : Twin.Bits := (!(z.1 && !z.2),z.1 && !z.2)
def clearStep : Twin.Update := fun _ => (true,false)

def burst : Program := fun k =>
  if k=0 then openStep else if k<9 then copyStep else clearStep

def release (n : Nat) := 8+n
def delay (n : Nat) : Program := fun k =>
  if k<release n then maskStep else burst (k-release n)

theorem registerMasked (s : Register) :
    s.advance maskStep=save s.answer := by cases s;decide +revert
theorem saved (a : Bool) : (save a).advance maskStep=save a := by decide +revert
theorem opened (a : Bool) : (save a).advance openStep=showBit a := by decide +revert
theorem copied (a : Bool) : (showBit a).advance copyStep=showBit a := by decide +revert
theorem cleared (s : Register) : s.advance clearStep=save true := rfl

def snapshot (s : Register) (n k : Nat) : Register :=
  if k=0 then s else if k≤release n then save s.answer
  else if k≤release n+9 then showBit s.answer else save true

theorem snapshot.equal (s : Register) (n k : Nat) : s.history (delay n) 0 k=snapshot s n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have l : 0<release n := by unfold release;omega
    rw [Register.history,Nat.zero_add,ih,snapshot,snapshot,delay,if_neg (by omega : k+1≠0)]
    by_cases a : k=0
    · subst k
      rw [if_pos l,if_pos rfl,if_pos (by omega),registerMasked]
    by_cases b : k<release n
    · rw [if_neg a,if_pos b,if_pos (by omega),if_pos (by omega),saved]
    rw [if_neg a,if_neg b,burst,if_neg (by omega : ¬k+1≤release n)]
    by_cases c : k=release n
    · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),opened]
    rw [if_neg (by omega : ¬k≤release n),if_neg (by omega : k-release n≠0)]
    by_cases d : k<release n+9
    · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),copied]
    rw [if_neg (by omega : ¬k-release n<9),if_neg (by omega : ¬k+1≤release n+9),cleared]

theorem snapshot.active (s : Register) (n k : Nat) :
    (s.history (delay n) 0 (k+1)).a=true ↔
      release n≤k ∧ k≤release n+8 ∧ s.answer=false := by
  rw [snapshot.equal,snapshot,if_neg (by omega)]
  split
  · simp [show ∀v,(save v).a=false by decide,show ¬release n≤k by omega]
  split
  · rw [show ∀v,(showBit v).a=(!v) by decide]
    cases s.answer <;> simp <;> omega
  simp [show (save true).a=false by decide,show ¬k≤release n+8 by omega]

theorem delay.cyclic (n : Nat) : Cyclic (delay n) (release n+9) 1 := by
  refine ⟨by decide,?_⟩
  intro k u
  unfold delay burst
  simp only [if_neg (by omega : ¬k+1<release n),if_neg (by omega : ¬k<release n),
    if_neg (by omega : k+1-release n≠0),if_neg (by omega : k-release n≠0),
    if_neg (by omega : ¬k+1-release n<9),if_neg (by omega : ¬k-release n<9)]

theorem delay.tail (n : Nat) : supply (delay n) (release n)=supply burst 0 := by
  have a (m k : Nat) : pile (delay n) (release n+k) m=pile burst k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [pile,pile,show release n+k+1=release n+(k+1) by omega,ih,delay,if_neg (by omega),
        show release n+k-release n=k by omega]
  funext i
  have z (m : Nat) : pile (delay n) (release n) m=pile burst 0 m := a m 0
  rw [supply,supply,z]

def bright := install burst (save false) (fun _ => false)
theorem bright.live : Station bright burst 0 (save false) := install.station _ _ _

end Rule30.MovingReel
