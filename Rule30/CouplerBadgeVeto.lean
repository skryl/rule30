import Rule30.CouplerBadgeTrial

/-! The single diagnostic flip preserves every input record at
every eastern position. It still vetoes every genuine later
transmission of this particular marker. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)
open Current (stamp hops Hear carried stopped date Range)
open Surge (rank scale)
open Beacon (Fires)

variable (P u : Word) (j n : Nat)

def diagnostic (t : Nat) :=
  if t<time P u j 0 then run ((code (prog P)).row u) t
  else run (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span (label P u) j)))
    (t-time P u j 0)

theorem outside (s : Int) (t : Nat)
    (l : tip (prog P) u+↑t≤s+↑(tag u).length) :
    diagnostic P u j t s=run ((code (prog P)).row u) t s := by
  rw [diagnostic]
  split
  · rfl
  rename_i e
  have z : Rightmost (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span (label P u) j)))
      (line P u j 0) (pin P u j 0-↑(span (label P u) j)) := by
    constructor
    · simp [Queue.Flare.Copy.flip]
    intro i p
    rw [Queue.Flare.Copy.flip,if_neg (by omega)]
  have y : pin P u j 0-↑(span (label P u) j)+↑(t-time P u j 0:Nat)<s := by
    unfold tip endAt panel packet at l
    rw [List.length_append,List.length_reverse] at l
    unfold pin label panel packet
    omega
  rw [(z.after _).2 s y,line,←run_add,Nat.add_sub_of_le (by omega),installed]
  rfl

theorem undamaged (d : Nat) :
    let s := tip (prog P) u+↑d
    diagnostic P u j d s=true ∧ (∀r<d,diagnostic P u j r s=false) ∧
      fits u (fun i => diagnostic P u j (d+i) s)=true := by
  have g := wake (begins (prog P) u) d
  dsimp only
  refine ⟨(outside P u j _ _ (by omega)).trans g.1,
    fun r h => (outside P u j _ _ (by omega)).trans (g.2 _ h),?_⟩
  have y := ((fromWake (prog P) u d u).2).mpr rfl
  simp only [fits,List.any_eq_true,List.all_eq_true,List.mem_range] at y ⊢
  obtain ⟨v,l,k⟩ := y
  exact ⟨v,l,fun i p => by rw [outside _ _ _ _ _ (by omega)];exact k i p⟩

theorem future (a : Nat) :
    diagnostic P u j (time P u j n+a)=run (cut P u j n) a := by
  have l : time P u j 0≤time P u j n := by
    apply Nat.mul_le_mul_left
    unfold stamp
    rw [Nat.mul_zero]
    omega
  rw [diagnostic,if_neg (by omega),cut,←run_add,
    show time P u j n+a-time P u j 0=time P u j n-time P u j 0+a by omega]

theorem canceled (f : Fires P u j false) (h : 67≤j) :
    ¬Hear (diagnostic P u j (time P u j n)) (station P u j n) := by
  have e := future P u j n 0
  rw [Nat.add_zero] at e
  rw [e]
  exact veto f h _ _ (Nat.zero_le _)

end Rule30.Coupler.Badge
