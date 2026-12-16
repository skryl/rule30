import Rule30.CouplerCellProfiles

/-! Two successive identical input traces constrain a much smaller
set of return words. Reject a suffix when every eastern choice leads
to a rejection or a mismatch of the input column. -/
namespace Rule30.Coupler.Wicket.Cell.Drive
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

open Center.Masks (pre pre_bit full full_bit zeroes zeroes_bit word_next)

def signal (p t : Nat) := p.testBit (t%22)

def clash (p t : Nat) :=
  (if localRule (east t) (signal p t) false=signal p (t+1) then 0 else zeroes 8 0) |||
  (if localRule (east t) (signal p t) true=signal p (t+1) then 0 else full 8 ^^^ zeroes 8 0)

def bad (p t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => clash p t ||| pre 8 (signal p t) (bad p (t+1) j)

def candidates := [0x170aa,0x970aa,0x972aa,0x15700a,0x15702a,0x297054,0x2972aa]

set_option maxHeartbeats 60000000 in
theorem table : ∀p∈coarse,p∈candidates ∨ bad p 0 41=full 8 := by decide +kernel

variable {p j : Nat}

theorem possible (e : ∀m<41,run x m (a+9)=east m)
    (v : ∀m≤41,run x m (a+10)=signal p m) (l : t+j≤41) :
    (bad p t j).testBit (word (run x t) (a+11) 8)≠true := by
  induction j generalizing t with
  | zero => simp [bad]
  | succ j ih =>
    intro g
    rw [bad,Nat.testBit_or,Bool.or_eq_true] at g
    rcases g with g|g
    · have z := v (t+1) (by omega)
      rw [run,step,show a+10-1=a+9 by omega,show a+10+1=a+11 by omega,
        e _ (by omega),v _ (by omega)] at z
      rw [clash,Nat.testBit_or] at g
      have s := short (run x t) (a+11) 8
      have y := zeroes_bit (show 0<8 by decide) s
      rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at y
      cases r : run x t (a+11) <;> rw [r] at z <;> rw [r] at y <;>
        split at g <;> (try split at g) <;> simp_all [y,Nat.testBit_xor,full_bit,s]
    apply ih (t:=t+1) (by omega)
    have d := word_next (run x t) (a+10) 8
    rw [show a+10+1=a+11 by omega,v _ (by omega)] at d
    rw [run,d]
    apply pre_bit _ _ (short ..)
    rw [crop];exact g

theorem twice (h : Loaded x a) (s : Sleep x a 2)
    (r : profile (run x 22) a=profile x a) :
    profile x a∈candidates := by
  have g := table _ (coarseProfile h (s 0 (by decide)))
  rcases g with g|g
  · exact g
  have v (m : Nat) (l : m≤41) : run x m (a+10)=signal (profile x a) m := by
    rw [signal]
    by_cases y : m<22
    · rw [Nat.mod_eq_of_lt y,profile,digit y]
    rw [←r,profile,digit (by omega : m%22<22),←run_add,show 22+m%22=m by omega]
  have f := possible (fun m l => (pair h s (t:=m) (by omega)).2) v
    (show 0+41≤41 by decide)
  rw [g,full_bit,decide_eq_true (short ..)] at f
  contradiction

end Rule30.Coupler.Wicket.Cell.Drive
