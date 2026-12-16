import Rule30.TrackChimeFrostFlightInstall

/-! Every selected incoming packet of every live command is followed
by the first unfiltered fresh packet reaching its break. That packet
reaches the next, strictly deeper, command on the same binary orbit. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line takeOne)

variable (p : CTS.Program) (w : Word)

theorem brokenAt (i k : Nat) (h : line p w i=[] → k%2=0) (s : Nat) :
    breaks (seed w) (tick p w i k) s ↔ s=site p w i := by
  obtain ⟨a,e,z⟩ := factor _ _ _ _ h
  rw [seed,moveBreak,restoredAge,e,failureAt _ _ _ z,site]

theorem reachedAt (i k : Nat) (h : line p w i=[] → k%2=0) (s : Nat) :
    flightTo (seed w) (tick p w i k) s ↔ s≤site p w i := by
  obtain ⟨a,e,z⟩ := factor _ _ _ _ h
  rw [seed,moveFlight,restoredAge,e,passage _ _ _ z,site]

theorem fartherAt (i : Nat) : site p w i<site p w (i+1) := by
  have e (a : Option Bool) : Snap.depth a≤2 := by
    cases a with
    | none => decide
    | some a => cases a <;> decide
  have := e (line p w i).head?
  apply ordered
  unfold order
  omega

theorem spanNext (i : Nat) (h : line p w i≠[]) :
    spacing p w (i+1)=8^(send p w i).length*spacing p w i := by
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [spacing,spacing,HiddenTile.Ivy.Fifo.tick,e,stretched,Drum.tail,Drum.tail,send,e]
  cases b <;> simp [takeOne,Snap.app,List.length_cons,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  rw [Nat.mul_left_comm]
  rfl

theorem departure (i k : Nat) (h : line p w i≠[]) :
    due p w (i+1) k=due p w i (pick p w i k)+2^order p w i := by
  rw [due,due,step _ _ _ h,spanNext _ _ _ h,pick,Nat.add_mul,Nat.mul_assoc k]
  omega

theorem unclocked (i k : Nat) (h : line p w i≠[]) :
    firstPass (seed w) (tick p w i (pick p w i k)) (site p w i) (tick p w (i+1) k) := by
  obtain ⟨a,e,z⟩ := factor p w i (pick p w i k) (fun l => (h l).elim)
  rw [seed,movePass,restoredAge,restoredAge,departure _ _ _ _ h,e,site]
  exact returnAt _ _ z

theorem regenerate (i : Nat) (g : line p w i≠[]) :
    firstPass (seed w) (tick p w i (Snap.pack (send p w i))) (site p w i)
      (tick p w (i+1) 0) ∧
    breaks (seed w) (tick p w (i+1) 0) (site p w (i+1)) ∧ site p w i<site p w (i+1) := by
  have y := unclocked p w i 0 g
  simp only [pick,Nat.zero_mul,Nat.add_zero] at y
  exact ⟨y,(brokenAt p w (i+1) 0 (fun _ => rfl) _).mpr rfl,fartherAt _ _ _⟩

theorem drained (i : Nat) :
    breaks (seed w) (tick p w i 0) (depth (3*i)) ↔ line p w i=[] := by
  rw [brokenAt _ _ _ _ (fun _ => rfl),site,order]
  cases line p w i with
  | nil => simp [Snap.depth]
  | cons b v =>
    have f : 0<Snap.depth (b::v).head? := by cases b <;> simp [Snap.depth]
    have a := ordered (3*i) (3*i+Snap.depth (b::v).head?) (by omega)
    exact ⟨fun q => (Nat.ne_of_lt a q).elim,fun y => by contradiction⟩

end Rule30.TrackChime.Frost.Flight
