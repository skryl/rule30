import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopSpan

/-! The entire vector of western tapes repeats after a finite prefix.
A collision in a bounded search gives both the period and its start. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem collision (p : Nat) (f : Nat → Nat) (b : ∀i,i≤p → f i<p) :
    ∃k l,k<l ∧ l≤p ∧ f k=f l := by
  induction p generalizing f with
  | zero =>
    have z := b 0 (by decide)
    omega
  | succ p ih =>
    by_cases d : ∃i,i≤p ∧ f (i+1)=f 0
    · obtain ⟨i,l,e⟩ := d
      exact ⟨0,i+1,by omega,by omega,e.symm⟩
    have diff (i : Nat) (l : i≤p) : f (i+1)≠f 0 := fun e => d ⟨i,l,e⟩
    let g (i : Nat) := if f (i+1)<f 0 then f (i+1) else f (i+1)-1
    have r (i : Nat) (l : i≤p) : g i<p := by
      have h := b (i+1) (by omega)
      have q := b 0 (by omega)
      have v := diff i l
      unfold g
      split <;> omega
    obtain ⟨k,l,lt,le,e⟩ := ih g r
    refine ⟨k+1,l+1,by omega,by omega,?_⟩
    have h := diff k (by omega)
    have j := diff l le
    unfold g at e
    split at e <;> split at e <;> omega

variable {n : Nat} (a : Control n)

def column (k : Nat) := pack (fun i =>
    if l : i/16<n then tape a ⟨i/16,l⟩ (k+1+i%16) else false) (16*n)

theorem field (k : Nat) (q : Fin n) (i : Nat) (l : i<16) :
    (column a k).testBit (16*q.val+i)=tape a q (k+1+i) := by
  rw [column,pack_bit,decide_eq_true (by omega),Bool.true_and,dif_pos (by omega)]
  have r : (⟨(16*q.val+i)/16,by omega⟩ : Fin n)=q := Fin.ext (by dsimp;omega)
  rw [r,show (16*q.val+i)%16=i by omega]

theorem repeat_from {k l : Nat} (h : column a k=column a l) (d : Nat) :
    Span a (k+d) (l+d) := by
  induction d with
  | zero =>
    intro q i m
    rw [Nat.add_zero,Nat.add_zero,←field a _ _ _ m,h,field a _ _ _ m]
  | succ d ih => exact shift ih

theorem periodic :
    ∃s p : Nat,0<p ∧ s+p≤2^(16*n)+1 ∧
      ∀q : Fin n,∀i≥s,tape a q (i+p)=tape a q i := by
  obtain ⟨k,l,lt,le,h⟩ := collision (2^(16*n)) (column a) (fun _ _ => pack_lt _ _)
  refine ⟨k+1,l-k,by omega,by omega,?_⟩
  intro q i li
  have z := repeat_from a h (i-(k+1)) q 0 (by decide)
  rw [show k+(i-(k+1))+1+0=i by omega,
      show l+(i-(k+1))+1+0=i+(l-k) by omega] at z
  exact z.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
