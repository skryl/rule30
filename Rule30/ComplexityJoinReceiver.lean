import Rule30.ComplexityJoinBoard
import Rule30.BobbinLogicTailPrimeRotorCap

/-!
Connect a mixed sequence of X, L and H fields to the stationary
receiver. Both the incoming period count and the output position
are determined entirely by the kinds of the fields.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.SelectMap.Receiver
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity.Positive (Pin)
set_option maxHeartbeats 4800000
set_option maxRecDepth 9800
set_option Elab.async false
variable {α : Type} (v : α → Bool) (w : Script α)


def pad := (13*(1+charge w))%20
def epochs := (1+charge w+3*pad w)/20
def wall := 36+width w+756+56*pad w
def limit := 4*epochs w+9
def result := Amplifier.test (execute v w 2)
def rank := 4*epochs w+8+(result v w).toNat
def west := tape (Amplifier.chain 5) (Machine.Fixed.preload (pad w) Rotor.entrance)
def seed := Rec.concat Finger.header 36 (tape (layout v w) (west w))

theorem adjust : 1+charge w+3*pad w=20*epochs w := by
  unfold epochs pad
  omega

theorem start :
    Future (seed v w) 36 (history.reverse++pattern 2) := by
  refine Race.Guard.agree (by decide) (Finger.start []) ?_
  intro i l
  rw [seed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem source : Weight.State (seed v w) 36 1 2 := by
  obtain ⟨p,m⟩ := Live.split (start v w)
  exact ⟨p,⟨m⟩⟩

theorem register :
    Weight.State (seed v w) (36+width w) (1+charge w) (execute v w 2) ∧
      drop (seed v w) (36+width w)=west w := by
  have g := panel v w 2
  have l : drop (seed v w) 36=tape (layout v w) (west w) := Rec.tail _ _ _
  obtain ⟨a,b⟩ := Weight.cross g (by decide) (source v w) l
  exact ⟨⟨a,b⟩,g.after l⟩

theorem ready :
    Running (seed v w) (wall w) (5*rank v w) false ∧
      drop (seed v w) (wall w)=Rotor.entrance := by
  obtain ⟨f,l⟩ := register v w
  obtain ⟨g,r⟩ := Amplifier.release (s:=Machine.Fixed.preload (pad w) Rotor.entrance)
    5 (by omega) f l
  have h := Machine.Fixed.add3 (pad w) (by omega) g r
  have e := adjust w
  rw [show Amplifier.length 5=756 by rfl,
    show 1+charge w+Amplifier.gain 5 (execute v w 2)+3*pad w=5*rank v w by
      unfold rank result Amplifier.gain;omega] at h
  exact h

theorem included : rank v w≤limit w := by
  unfold rank limit;cases result v w <;> simp

theorem warm (j : Nat) (l : j<36+width w) :
    steps (seed v w) 2 j=SelectMap.seed (layout v w) j := by
  rw [SelectMap.warm]
  apply Machine.Fixed.tickSame (n:=36+width w) _ _ _ l
  intro i e
  rw [seed,prepare,Rec.concat,Rec.concat]
  split
  · rfl
  exact Prime.early _ _ _ _ (by rw [span_eq];omega)

theorem rest : drop (steps (seed v w) 2) (36+width w)=fillTrace Switch.two (west w) := by
  have h : Future (seed v w) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start v w
    rw [e] at f
    exact (Live.split f).1
  have t : trace (steps (seed v w) 2) 36 2=Switch.two := h
  rw [Rec.split,Repeat.before,t,seed,Rec.tail,Switch.shifted,←span_eq v w,Switch.load_tail]

def ray (j : Nat) : Pin α :=
  if j<36+width w then SelectMap.wire w (-↑j)
  else Rule30.Complexity.Uniform.literal (fillTrace Switch.two (west w) (j-(36+width w)))

theorem copied (j : Nat) : Rule30.Complexity.Positive.load v (ray w j)=steps (seed v w) 2 j := by
  rw [ray]
  split
  next h =>
    rw [warm v w j h,literal_wires,board,RingScan.row,if_neg (by omega),
      Int.neg_neg,Int.toNat_ofNat]
  next h =>
    rw [Rule30.Complexity.Uniform.value,←rest v w,drop,Nat.add_sub_of_le (by omega)]

end Field.Pair.Prime.SelectMap.Receiver
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
