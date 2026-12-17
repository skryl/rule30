import Rule30.PentaTollSwiftBootSoloTransferRun

/-! A finite western prefix suffices for every signal and pickup
used in the countdown and transfer tests. Hence their finite tests
are equivalent to the conditions on the true infinite orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Phase

def trial (p : Phase) (m : Nat) (b : Bool) (w : List Bool) : Row := fun i =>
  if i < -↑(344+69537*m:Nat) then false
  else if i< -59 then Ring.west (p.prepare m) (i+59)
  else Loop.row b w i

theorem agrees (p : Phase) (m : Nat) (b : Bool) (w : List Bool)
    (i : Int) (l : -↑(344+69537*m:Nat)≤i) :
    p.trial m b w i=p.raw b w i := by
  rw [trial,if_neg (by omega),p.installed,Attach.encode,Attach.row]
  split
  · exact (Loop.westPins (p.pins m) (i+59) (by omega) (by omega)).symm
  rfl

theorem finite (p : Phase) (m : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j≤m) :
    seen (p.trial m b w) j=seen (p.raw b w) j :=
  cone (p.agrees m b w) _ _ (by omega)

theorem contacts (p : Phase) (m : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j<m) :
    let x := p.trial m b w
    let y := p.raw b w
    Down.low x j=Down.low y j ∧ Down.high x j=Down.high y j ∧
      Down.zero x j=Down.zero y j ∧ Transfer.late x j=Transfer.late y j := by
  have g := cone (p.agrees m b w)
  exact ⟨g _ _ (by omega),g _ _ (by omega),g _ _ (by omega),g _ _ (by omega)⟩

theorem sends (p : Phase) (m : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j<m) :
    Transfer.send (p.trial m b w) j=Transfer.send (p.raw b w) j := by
  obtain ⟨a,t,u,v⟩ := p.contacts m b w j l
  rw [Transfer.send,Transfer.send,Down.send,Down.send,a,t,u,v]

end Phase

namespace Down

theorem agree {x y : Row} (j n : Nat)
    (h : ∀i,i<j+n+1 → seen x i=seen y i) : Starts x j n ↔ Starts y j n := by
  induction n generalizing j with
  | zero => rw [empty,empty,h j (by omega)]
  | succ n ih => rw [split,split,h j (by omega),ih _ (fun i l=>h _ (by omega))]

theorem input {x y : Row} (j n : Nat)
    (h : ∀i,i<j+wait n+1 → seen x i=seen y i) : Tape x j n ↔ Tape y j n := by
  induction n generalizing j with
  | zero => exact agree _ _ h
  | succ n ih =>
    rw [wait] at h
    rw [Tape,Tape,agree j _ (fun i l=>h _ (by omega)),ih _ (fun i l=>h _ (by omega))]

theorem test (b : Bool) (w : List Bool) (n : Nat) :
    Tape (control.trial (wait n+1) b w) 0 n ↔
      Starts (control.raw b w) 0 n ∧ Returns (control.raw b w) 0 n :=
  (input _ _ (fun _ l=>control.finite _ b w _ (by omega))).trans
    (exactTape (live b w) (initial _))

end Down

namespace Transfer

theorem pendingEq (b : Bool) (w seed : List Bool) (m j : Nat) (l : j≤m) :
    pending (Down.control.trial m b w) 0 seed j=pending (Down.control.raw b w) 0 seed j := by
  induction j with
  | zero => simp only [pending]
  | succ j ih => rw [pending,pending,ih (by omega),Down.control.sends _ _ _ _ (by omega)]

theorem test (c : Bool) (w : List Bool) (a b : Nat) :
    Ordered (Down.control.trial (duration a b) c w) 0 a b ↔
      Ordered (Down.control.raw c w) 0 a b := by
  constructor <;> intro g j l <;> have t := g j l
  · rw [pendingEq _ _ _ _ _ (by omega),Down.control.finite _ _ _ _ (by omega)] at t
    exact t
  rw [pendingEq _ _ _ _ _ (by omega),Down.control.finite _ _ _ _ (by omega)]
  exact t

end Transfer
end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
