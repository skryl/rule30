import Rule30.CompassBellApertureSevenRotorVeto

/-!
A schedule lists diagnostic changes on a copy of the run. False
leaves the row alone. True toggles exactly one site. The local
detector stays armed at every intermediate tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor

def cost : List Bool → Nat
  | [] => 0
  | b::cs => length b+cost cs

def count : List Bool → Nat
  | [] => 0
  | b::cs => b.toNat+count cs

def play (r : Nat) : List Bool → Row → Row
  | [],s => s
  | b::cs,s => play r cs (run (act (r+2*cs.length) b s) (length b))

def Clear (r : Nat) : List Bool → Row → Prop
  | [],_ => True
  | b::cs,s =>
    let z := act (r+2*cs.length) b s
    s (site (r+2*cs.length))=true ∧
      (∀ i<length b,¬alarm.fires (run z i)) ∧ Veto (r+2*cs.length) b z ∧ Clear r cs (run z (length b))

theorem timing (cs : List Bool) :
    count cs≤cs.length ∧ cost cs+84*count cs=140*cs.length := by
  induction cs with
  | nil => decide
  | cons b cs ih =>
    cases b <;> simp only [count,cost,length,List.length_cons,Bool.toNat_false,
      Bool.toNat_true,Bool.false_eq_true,if_false,if_true] <;> omega

theorem phase {d t : Nat} (h : d%7=t%7) (w : Rail) (k : Nat) :
    delayRail w d k=delayRail w t k := by
  induction k generalizing d t with
  | zero => rfl
  | succ k ih =>
    rw [delayRail,delayRail,ih (show (d+1)%7=(t+1)%7 by omega),
      show clock d=clock t by rw [clock,clock,h]]

theorem splitRail {d : Nat} (u : d%7=0) (w : Rail) (k : Nat) :
    delayRail w 0 (d+k)=delayRail (delayRail w 0 k) 0 d := by
  rw [Duet.Loop.delay_add,Nat.zero_add,phase (t:=0) u]

theorem actPaste (r : Nat) (b : Bool) (w : Rail) (s : Row) :
    act r b (paste w s)=paste w (act r b s) := by
  cases b
  · rfl
  funext i
  by_cases h : i≤0
  · simp [act,paste,h,flip,show i≠Rotor.site r by unfold Rotor.site;omega]
  simp [act,paste,h,flip]

variable {r : Nat} {s : Row}

theorem Loaded.edited (h : Loaded s (r+2)) (b : Bool) : Stable (act r b s) := by
  intro i u
  cases b <;> simp [act,flip,h.ready i u,show i≠Rotor.site r by unfold Rotor.site;omega]

theorem Loaded.stage (h : Loaded s (r+2)) (b : Bool) (w : Rail) (k : Nat) :
    Gap (act r b (paste (delayRail w 0 (length b+k)) s)) (length b)
      (paste (delayRail w 0 k) (run (act r b s) (length b))) := by
  rw [splitRail (by cases b <;> decide : length b%7=0),actPaste]
  exact prelude _ (h.edited b) (h.advance b).quiet

theorem Loaded.response (h : Loaded s (r+2)) (b : Bool) (w : Rail) (k : Nat) :
    Veto r b (act r b (paste (delayRail w 0 (length b+k)) s)) := by
  have v : 55<length b := by cases b <;> decide
  have l := prelude (delayRail w (0+55) (length b+k-55)) (d:=0) (n:=55) (h.edited b)
    (fun i a => (h.advance b).quiet i (by omega))
  rw [←Duet.Loop.delay_add,Nat.add_sub_of_le (show 55≤length b+k by omega)] at l
  rw [actPaste,Veto,l.eq,paste,if_neg (by unfold contact;omega),
    paste,if_neg (by unfold contact;omega)]
  exact h.veto b

theorem Loaded.execute (cs : List Bool) (h : Loaded s (r+2*cs.length)) (w : Rail) (k : Nat) :
    let y := paste (delayRail w 0 (cost cs+k)) s
    Loaded (play r cs s) r ∧ Clear r cs y ∧
      play r cs y=paste (delayRail w 0 k) (play r cs s) := by
  induction cs generalizing s with
  | nil => exact ⟨by simpa using h,trivial,by simp [cost,play]⟩
  | cons b cs ih =>
    have u : Loaded s (r+2*cs.length+2) := by
      rw [show r+2*cs.length+2=r+2*(b::cs).length by simp;omega]
      exact h
    have e := u.stage b w (cost cs+k)
    obtain ⟨l,f,g⟩ := ih (loaded (u.advance b))
    dsimp only [cost,play,Clear]
    rw [Nat.add_assoc,e.eq]
    exact ⟨l,⟨by rw [paste,if_neg (by unfold Rotor.site;omega),u.site],e.silent,u.response b w (cost cs+k),f⟩,g⟩

end Rule30.Watched.Control.Seven.Edge.Rotor
