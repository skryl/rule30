import Rule30.LampStopQuintWireRun

/-!
Only a finite part of a job's continuation can affect a given
initial cell. The same comparison permits an arbitrary spatial
translation, needed when the stream returns in a moving frame.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile.Restart (under)
open HiddenTile.Birch (sameRewind)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x y : Row} {j c i : Int}

private theorem inverse (p : Nat → Nat) (d : Nat) (l : i<j-↑d)
    (h : ∀r,i+↑d≤r → r<j → x r=y (r+c)) :
    under p j d x i=under p (j+c) d y (i+c) := by
  rw [under,under,show j+c-↑d-(i+c)-1=j-↑d-i-1 by omega]
  apply sameRewind
  intro r q
  rw [show j+c-↑r-1=j-↑r-1+c by omega]
  exact h _ (by omega) (by omega)

private theorem card (w : Word)
    (h : ∀r,i+10≤r → r<j-3 → x r=y (r+c)) :
    plant j w x i=plant (j+c) w y (i+c) := by
  rw [plant,plant,show j+c-3=j-3+c by omega]
  by_cases p : i<j-13
  · rw [if_pos p,if_pos (by omega)]
    exact inverse _ _ (by omega) (fun r v => h r (by omega))
  rw [if_neg p,if_neg (show ¬i+c<j+c-13 by omega),show i+c-(j+c-13)=i-(j-13) by omega]
  simp

private theorem at_face (s : State) (h : i<j-13 → x i=y (i+c)) :
    face j s x i=face (j+c) s y (i+c) := by
  rw [face,face]
  by_cases p : i<j-13
  · rw [if_pos p,if_pos (by omega),h p]
  rw [if_neg p,if_neg (show ¬i+c<j+c-13 by omega),show i+c-(j+c-13)=i-(j-13) by omega]
  simp

private theorem at_merge (v : List Merge.Op)
    (h : ∀r,i+30*↑v.length≤r → r<j-12*↑v.length-13 → x r=y (r+c)) :
    Merge.supply x j v i=Merge.supply y (j+c) v (i+c) ∨ j-13≤i := by
  induction v generalizing j i with
  | nil =>
    rw [Merge.supply,Merge.supply]
    by_cases q : i<j-13
    · exact Or.inl (h _ (by simp) (by simp;omega))
    exact Or.inr (by omega)
  | cons a v ih =>
    left
    rw [Merge.supply,Merge.supply,Merge.bundle,Merge.bundle,
      show j+c-4=j-4+c by omega,show j+c-8=j-8+c by omega,show j+c-12=j-12+c by omega]
    rw [List.length_cons] at h
    apply card
    intro r hr _
    apply card
    intro s hs _
    apply card
    intro t ht _
    apply at_face
    intro l
    exact (ih (j:=j-12) (i:=t) (fun m q u => h _ (by omega) (by omega))).resolve_right (by omega)

private theorem at_stage (b : Bool) (s : State) (m : Nat)
    (h : ∀r,i+10*↑m≤r → r<j-4*↑m-13 → x r=y (r+c)) :
    stage j b s x m i=stage (j+c) b s y m (i+c) := by
  induction m generalizing j i with
  | zero =>
    rw [stage,stage]
    exact at_face _ (fun l => h _ (by omega) (by omega))
  | succ m ih =>
    rw [stage,stage,show j+c-4=j-4+c by omega]
    apply card
    intro r q _
    exact ih (fun t p w => h _ (by omega) (by omega))

private theorem at_shell (o : Bool)
    (h : ∀r,i+42≤r → r<j-30 → x r=y (r+c)) :
    shell j false o x i=shell (j+c) false o y (i+c) := by
  rw [shell,shell,show j+c-4=j-4+c by omega,show j+c-8=j-8+c by omega,
    show j+c-12=j-12+c by omega,show j+c-16=j-16+c by omega]
  apply card
  intro r hr _
  apply card
  intro s hs _
  apply card
  intro t ht _
  rw [plate,plate,show j-12+c-3=j-12-3+c by omega]
  by_cases p : t<j-12-15
  · rw [if_pos p,if_pos (by omega)]
    apply inverse _ _ (by omega)
    intro k q _
    rw [port,port]
    by_cases z : k<j-16-14
    · rw [if_pos z,if_pos (by omega)]
      exact h _ (by omega) (by omega)
    rw [if_neg z,if_neg (show ¬k+c<j-16+c-14 by omega),show k+c-(j-16+c-14)=k-(j-16-14) by omega]
    simp
  rw [if_neg p,if_neg (show ¬t+c<j-12+c-15 by omega),show t+c-(j-12+c-15)=t-(j-12-15) by omega]
  simp

theorem localize (a : Job)
    (h : ∀r,i+522≤r → r<j-208-13 → x r=y (r+c)) :
    install j a x i=install (j+c) a y (i+c) := by
  rw [install,install,enter,enter,tailstock,tailstock,latch,latch,
    show j+c-16=j-16+c by omega,show j+c-40=j-40+c by omega]
  apply at_shell
  intro r hr _
  apply at_stage
  intro s hs u
  apply Or.resolve_right (at_merge _ _)
  · omega
  rw [Merge.length]
  exact fun t p v => h _ (by omega) (by omega)

end Rule30.LampStop.Quint.Wire
