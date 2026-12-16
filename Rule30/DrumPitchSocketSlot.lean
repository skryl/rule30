import Rule30.DrumPitchSocketTrain

/-! Complete pin trace and the two lamp columns, including the final quiet group of every slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta
variable {x : Row} {ys : List Nat} {u : Data} {a r : Bool} {n k : Nat}

theorem Loaded.early (h : Loaded x ys a r n u) (l : k≤n) :
    Panel (Tern.frame x (5*k)) (after a r (n-k)++ys) (style a r n k) u := by
  cases k with
  | zero => rw [Nat.mul_zero,zero,Nat.sub_zero,style,if_pos rfl];exact h.panel
  | succ k =>
    have t := h.afterFirst
    rw [after,show train a n=train a (k+(n-(k+1)+1)) by congr 1;omega,trainSplit,
      unfoldTrain,List.append_assoc,List.append_assoc,List.append_assoc] at t
    have z := repeatGroups t
    rw [← stepBy_add,← (formats a r u).2.2.1] at z
    have v := Socket.panel z
    rw [aligned,show 1+(4+5*k)=5*(k+1) by omega] at v
    rw [style,if_neg (by omega),if_pos l,after,List.append_assoc]
    exact v

theorem Loaded.last (h : Loaded x ys a r n u) :
    Panel (Tern.frame x (5*(n+1))) ys (close a r) u := by
  have t := h.afterFirst
  rw [after,List.append_assoc] at t
  have z := repeatGroups t
  rw [← stepBy_add,← (formats a r u).2.2.2.2.1] at z
  have v := Socket.panel z
  rw [aligned,show 1+(4+5*n)=5*(n+1) by omega] at v
  exact v

theorem Loaded.group (h : Loaded x ys a r n u) (l : k≤n+1) :
    ∃zs,Panel (Tern.frame x (5*k)) zs (style a r n k) u := by
  by_cases e : k≤n
  · exact ⟨_,h.early e⟩
  rw [show k=n+1 by omega,style,if_neg (by omega),if_neg (by omega)]
  exact ⟨_,h.last⟩

theorem enabled (a r : Bool) (n k : Nat) :
    activeGroup (style a r n k)=(decide (k=0) && a) ∧
    lit (style a r n k)=(decide (k≤n) && a) := by
  by_cases z : k=0
  · subst k
    cases a <;> simp [style] <;> decide
  by_cases l : k≤n
  · cases a <;> simp [style,z,l] <;> decide
  cases a <;> cases r <;> simp [style,z,l] <;> decide

theorem Loaded.pins (h : Loaded x ys a r n u) (i : Nat) (l : i<blocks n) :
    Tern.pin x i=(decide (i=0) && (a && front u)) := by
  obtain ⟨zs,d⟩ := h.group (k:=i/5) (by unfold blocks at l;omega)
  have z := d.pins (i%5) (by omega)
  rw [Tern.pin,← compose,show 5*(i/5)+i%5=i by omega,(enabled ..).1] at z
  rw [Tern.pin,z]
  by_cases e : i=0
  · simp [e]
  by_cases v : i%5=0
  · simp [e,show i/5≠0 by omega]
  simp [e,v]

theorem Loaded.lamps (h : Loaded x ys a r n u) (l : k≤n+1) :
    Tern.lamp x (5*k+2)=false ∧ Tern.lamp x (5*k+4)=(decide (k≤n) && (a && front u)) := by
  obtain ⟨zs,d⟩ := h.group l
  have z := d.lamps
  rw [← atLamp,← atLamp,← compose,← compose,(enabled ..).2,Bool.and_assoc] at z
  rw [← atLamp,← atLamp]
  exact z

theorem Loaded.flip (h : Loaded x ys a r n u) (l : k≤n) (e : a=true) :
    Held (stepBy (fire (Tern.frame x (5*k+4))) (5*(n-k)+5)) ys 20
      (entry (turn r (invert u))) := by
  subst a
  have z := (h.early l).flip (by rw [(enabled ..).2,decide_eq_true l];rfl)
  rw [← compose] at z
  exact finish z

end Rule30.DrumPitch.Carry.Duplex.Socket
