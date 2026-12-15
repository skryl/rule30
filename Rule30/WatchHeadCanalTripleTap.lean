import Rule30.WatchHeadCanalTripleWindow

/-! Literal values at the two later Queue visits. A middle one
is unmarked, yet its actual append can shift the later inspection
by an arbitrarily large number of ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
open Watched.Control.Motion.Vault (Ray.walk)

private theorem reduced (x : Fast.Clock) (r : Nat) :
    x.row r (x.tap 7)=x.row (r%256) (x.tap 7) := by
  have e (s k : Nat) : x.row (s+256*k) (x.tap 7)=x.row s (x.tap 7) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ((x.front _ 8).2 _ (x.decrease 7)).trans ih
  have f := e (r%256) (r/256)
  rwa [Nat.mod_add_div] at f

set_option Elab.async false
set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
private theorem tested : ∀ b c : Bool,
    (Ray.walk (roof false b c) 96).testBit 5=(!b) ∧
    (Ray.walk (roof false b c) (if b then 352 else 864)).testBit 0=(!c) := by
  decide +kernel

variable (h n : Nat) (b c : Bool)

theorem middleTap :
    let x := sender n false b c
    x.row 3 (x.tap 4)=(!b) ∧ run x.x 96 (site n+149)=(!b) := by
  intro x
  have e := ((installed n false b c).run 96 5).trans (tested b c).1
  rw [Ruler.frame,show site n+48+↑(5:Nat)+↑(96:Nat)=site n+149 by omega] at e
  refine ⟨?_,e⟩
  rw [show x.tap 4=site n+53 from (focus _ _ _ _).2.1]
  change run (board n false b c) 96 (site n+53+↑(96:Nat))=_
  rw [show site n+53+↑(96:Nat)=site n+149 by omega,e]

theorem lastTap :
    let x := sender n false b c
    x.row (age h b) (x.tap 7)=(!c) ∧
    run x.x (32*age h b) (site n+48+↑(32*age h b:Nat))=(!c) := by
  intro x
  have e : x.tap 7=site n+48 := (focus _ _ _ _).2.2
  have q : x.row (age h b) (x.tap 7)=(!c) := by
    rw [reduced,e]
    have l : 32*(age h b%256)=(if b then 352 else 864) := by
      cases b <;> simp [age,costB] <;> omega
    change Ruler.frame (board n false b c) (32*(age h b%256)) (site n+48)=_
    rw [l]
    have g := ((installed n false b c).run (if b then 352 else 864) 0).trans (tested b c).2
    rwa [Int.natCast_zero,Int.add_zero] at g
  exact ⟨q,by rw [e] at q;exact q⟩

theorem sameTime :
    let p := board n false b true
    let q := board n false b false
    let t := 32*age h b
    (∀ i<site n+48, p i=q i) ∧
    Rightmost (run p t) (run q t) (site n+48+↑t) ∧
    run p t (site n+48+↑t)=false ∧ run q t (site n+48+↑t)=true := by
  intro p q t
  refine ⟨?_,?_,(lastTap h n b true).2,(lastTap h n b false).2⟩
  · intro i l
    rw [show p=flip q (site n+48) from lastCell _ _ _,flip,trial,if_neg (by omega)]
  apply Rightmost.after
  rw [show p=flip q (site n+48) from lastCell _ _ _]
  constructor
  · rw [flip,trial,if_pos rfl]
    cases q (site n+48) <;> decide
  intro i l
  rw [flip,trial,if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
