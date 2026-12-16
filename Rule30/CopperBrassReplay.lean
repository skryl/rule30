import Rule30.CopperBrassEncoding

/-! The actual three observations and memory agree through the requested finite rounds. Thereafter every physical observation is idle, with no observer timeout. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

variable {p : CTS.Program} {w : Word}

theorem same_above (u : Nat → Bool) (k : Nat) (j : Int) (l : wire k<j) :
    Alto.board p w (shorten u k) j=Alto.board p w u j := by
  rw [Alto.board,Alto.board]
  split
  · apply Alto.east _ _ l
    intro i a
    exact if_pos a
  rfl

theorem early (h : i<k) :
    observation (Alto.board p w (shorten u k)) i=observation (Alto.board p w u) i := by
  have g (t : Nat) (l : t≤7) :
      run (frame (Alto.board p w (shorten u k)) i) t 0=
        run (frame (Alto.board p w u) i) t 0 := by
    rw [frame,frame,←run_add,←run_add]
    exact light_cone (fun j e _ => same_above _ _ _ (by unfold wire;omega))
  unfold observation Solo.output
  exact congr (congr (congrArg Solo.classify (g 0 (by decide))) (g 5 (by decide))) (g 7 (by decide))

theorem remembers {f g : Nat → Solo.Mark} (a : ∀j<k,f j=g j) (h : i≤k) :
    Solo.memory f i=Solo.memory g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Solo.memory,Solo.memory,ih (by omega),a i (by omega)]

theorem late (h : k≤i) :
    observation (Alto.board p w (shorten u k)) i=.idle := by
  obtain ⟨e,g⟩ := Meter.stationary
  rw [same_meter (western p w _) g]
  exact Solo.idle g (show shorten u k i=false from if_neg (Nat.not_lt_of_le h))

theorem actual (p : CTS.Program) (w : Word) (u : Nat → Bool) (k i : Nat) :
    report (Alto.board p w (shorten u k)) i ↔ i<k ∧ report (Alto.board p w u) i := by
  by_cases h : i<k
  · rw [report,report,Solo.rings,Solo.rings,remembers (fun j a => early (p:=p) (w:=w) (u:=u) a) (Nat.le_of_lt h),early h,and_iff_right h]
  rw [report,Solo.rings,late (Nat.le_of_not_gt h)]
  simp [h]

theorem exact (p : CTS.Program) (w : Word) (u : Nat → Bool) (k i : Nat) :
    Alto.report ((installation u k p).row w) i ↔ i<k ∧ Alto.report (Alto.board p w u) i := by
  rw [installed]
  exact actual ..

end Rule30.Copper.Brass
