import Rule30.WatchHeadCompareCounts
import Rule30.Preload

/-!
Compile a finite input one lap before the comparison starts. Rewind
only the interval below the five upper registers. The preceding
operation is real Rule 30 evolution from the compiled input.
-/
namespace Rule30.HeadCompare
open HeadBalances (Counts Holds Form Port Bits)
open PhaseReader (atSite)
open Preload (Before rewind)

private theorem prepare {v : Row} {j : Int} {n t w : Nat} {f : Preload.Bits}
    (h : Before v j n (rewind w t f)) (p : ∀ i : Nat, w.testBit i=v (j+i)) :
    Before (run v t) (j+↑t) n f := by
  induction t generalizing f with
  | zero => simpa [run,rewind] using h
  | succ t ih =>
    rw [rewind] at h
    have q : Packet.Has v j (2+2*t) w := fun i _ => p i
    rw [run,show j+↑(t+1)=j+↑t+1 by omega]
    exact (ih h).next (q.after t (Nat.le_refl _))

namespace Case
variable (c : Case)

def width := (c.now.right-17-c.start).toNat
def target (i : Nat) := c.channel (c.now.right-17-1-i)

def seed : Row := fun i =>
  if i<c.start-512 then decide (i=c.prior.left)
  else if i<c.prior.right-17 then
    rewind c.prior.bits.word 512 c.target (c.prior.right-17-1-i).toNat
  else c.prior.bits.word.testBit (i-c.prior.right+17).toNat

theorem initial : Holds c.seed c.prior := by
  have p := c.positions
  have z := c.prior_positions
  constructor
  · constructor
    · rw [seed,if_pos (by unfold start at *;omega),decide_eq_true rfl]
    intro i hi
    rw [seed,if_pos (by unfold start at *;omega)]
    exact decide_eq_false (by omega)
  intro i
  rw [atSite,seed,if_neg (by omega),if_neg (by omega),
    show (c.prior.right+(-17+↑i)-c.prior.right+17).toNat=i by omega]

theorem written :
    let j := c.now.right-15
    c.seed (j-512)=(!HeadSplit.odd c.b) ∧ run c.seed 512 j=HeadSplit.odd c.b := by
  have pre := (Form.port c.initial).read.2.2.1
  have h := c.initial.advance
  rw [c.changed] at h
  have post := (Form.port h).read.2.2.1
  rw [atSite,c.prior_positions.2,c.prior_bits] at pre
  dsimp only
  rw [show c.now.right-15-512=c.now.right-512+(-15) by omega,pre]
  constructor
  · simp [Bits.prior,now,Counts.bits]
  exact post

private theorem loaded : Before c.seed (c.prior.right-17) c.width
    (rewind c.prior.bits.word 512 c.target) := by
  intro i hi
  have z := c.prior_positions
  unfold width at hi
  rw [seed,if_neg (by omega),if_pos (by omega),
    show (c.prior.right-17-1-(c.prior.right-17-1-↑i)).toNat=i by omega]

theorem launch : Ready c (run c.seed 512) := by
  have h := c.initial.advance
  rw [c.changed] at h
  refine ⟨h,?_⟩
  have p : ∀ i : Nat, c.prior.bits.word.testBit i = c.seed (c.prior.right-17+i) := by
    intro i
    rw [show c.prior.right-17+↑i=c.prior.right+(-17+↑i) by omega]
    exact (Form.port c.initial) i
  have u := prepare c.loaded p
  rw [c.prior_positions.2,show c.now.right-512-17+↑(512:Nat)=c.now.right-17 by omega] at u
  intro i l g
  have z := u (c.now.right-17-1-i).toNat (by unfold width;omega)
  rw [target,show c.now.right-17-1-↑(c.now.right-17-1-i).toNat=i by omega] at z
  exact z

end Case
end Rule30.HeadCompare
