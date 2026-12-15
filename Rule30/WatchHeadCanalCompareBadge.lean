import Rule30.WatchHeadCanalCompareSleep

/-! At a particular stage of each transfer the packet carries a
zero at an address that is always high in a fresh comparison. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

private def badge : Nat → Stage → List Stage → Bool
  | 0,d,_ => decide (18<d.width) && d.free.all (fun v => !(d.val v).testBit 18)
  | _+1,_,[] => false
  | u+1,_,e::es => badge u e es

private theorem badgeAt {x : Row} {b : Int} {t k : Nat} {d : Stage} {ds : List Stage}
    (l : Lower x b t) (a : d.holds x b) (p : check t d ds=true)
    (h : badge k d ds=true) : run x k (b+19)=false := by
  induction k generalizing x t d ds with
  | zero =>
    obtain ⟨v,hv,z⟩ := a
    rw [badge,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    have e := h.2 v hv
    rw [Bool.not_eq_true'] at e
    rw [run,show b+19=b+1+↑(18:Nat) by omega,←z _ h.1,e]
  | succ k ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      rw [check,Bool.and_eq_true] at p
      obtain ⟨_,f,g⟩ := Stage.advance l a p.1
      rw [show k+1=1+k by omega,run_add]
      exact ih f g p.2 h


theorem transit {x : Row} {b : Int} (h : Pulse x (b+82)) :
    run x 52 (b+60)=false := by
  have q : badge 52 start crossing=true := by decide +kernel
  have g := badgeAt h.1.west h.ready crossed q
  rwa [show b+82-41+19=b+60 by omega] at g

theorem clean (r s k : Nat) : board .gt r s (origin k+60)=true := by
  rw [literal,if_neg,base]
  · rw [show ((origin k+60-1)%533).toNat=59 by unfold origin;omega]
    decide +kernel
  change ¬(_=origin r+55 ∨ _=origin s+61)
  unfold origin
  omega

set_option maxRecDepth 5000 in
theorem depart {m n : Nat} (p : n<m) : Pulse (run (board .gt m n) 206) (origin n) := by
  have h := earliest .gt m n
  rw [show min m n=n by omega,which,if_neg (by omega),if_pos p] at h
  have chk : inspect sends 206 0 (fuel .gt .right)=true := by decide +kernel
  exact (signal chk (origin n)).2.copy
    (fun i r => h.after 206 i (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
