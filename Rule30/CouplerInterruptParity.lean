import Rule30.CouplerInterruptParityTable

/-! Every uninterrupted train of four or more repairs forces a
toggle at the first variable site. Thus the comparison bit cannot
be freely delivered anew at each station of a sustained repair. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open CanalClimb

set_option exponentiation.threshold 1024
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

variable {x : Row} {d : Int} {n k : Nat}

private theorem boundary (h : Installed x d 4) (v : Bool) :
    (propagation 0).holds (run x 64) d false v := by
  rw [Installed,show d+123*↑(4:Nat)=d+492 by omega,show 16*4=64 by decide] at h
  let w := (propagation 0).word 0
  have a : ∀ i : Fin 492, w.testBit i.val=ground 0 (491-i.val) := by decide +kernel
  have b : ∀ i : Fin 93, w.testBit (492+i.val)=(stage 0).word.testBit i.val :=
    by decide +kernel
  refine ⟨0,by decide,?_,by simp⟩
  intro i hi
  change i<585 at hi
  by_cases e : i<492
  · rw [show d+1+↑i=d+492-↑(491-i:Nat) by omega,h.1]
    exact a ⟨i,e⟩
  obtain ⟨j,rfl⟩ : ∃ j, i=492+j := ⟨i-492,by omega⟩
  rw [show d+1+↑(492+j:Nat)=d+492+1+↑j by omega]
  exact (b ⟨j,by omega⟩).trans (h.2 j (show j<93 by omega))

private theorem middle (h : Installed x d 4) :
    (propagation 48).holds (run x 16) d true (run x 16 (d+231)) := by
  let v := run x 16 (d+231)
  have f (i : Nat) (e : i≤48) :
      (propagation i).holds (run x (64-i)) d false v := by
    induction i with
    | zero => exact boundary h v
    | succ i ih =>
      have u := ih (by omega)
      rw [show 64-i=64-(i+1)+1 by omega,run] at u
      have a : (propagation i).valid (propagation (i+1)) (decide (48≤i))=true :=
        progress ⟨i,by omega⟩
      rw [decide_eq_false (show ¬48≤i by omega)] at a
      exact Strip.back a u
  obtain ⟨i,a,g,_⟩ := f 48 (by decide)
  have k : ∀ j : Fin (propagation 48).count,
      (propagation 48).tags.testBit j.val=((propagation 48).word j.val).testBit 230 :=
    by decide +kernel
  refine ⟨i,a,g,fun _ => ?_⟩
  rw [show d+231=d+1+↑(230:Nat) by omega]
  exact (k ⟨i,a⟩).trans (g 230 (by decide))

theorem consecutive (h : Installed x d 4) :
    run x 16 (d+231)=(!x (d+108)) := by
  have f (i : Nat) (e : i≤16) :
      (propagation (48+i)).holds (run x (16-i)) d true (run x 16 (d+231)) := by
    induction i with
    | zero => exact middle h
    | succ i ih =>
      have u := ih (by omega)
      rw [show 16-i=16-(i+1)+1 by omega,run] at u
      have a : (propagation (48+i)).valid (propagation (48+i+1)) (decide (48≤48+i))=true :=
        progress ⟨48+i,by omega⟩
      rw [decide_eq_true (show 48≤48+i by omega)] at a
      exact Strip.back a u
  obtain ⟨i,a,g,e⟩ := f 16 (by decide)
  have k : ∀ j : Fin (propagation 64).count,
      (propagation 64).tags.testBit j.val=(!((propagation 64).word j.val).testBit 107) :=
    by decide +kernel
  rw [show d+108=d+1+↑(107:Nat) by omega]
  exact (e rfl).symm.trans ((k ⟨i,a⟩).trans (congrArg (!·) (g 107 (by decide))))

def sample (x : Row) (d : Int) (k : Nat) :=
  run x (16*k) (d+123*↑k+108)

theorem alternates (h : Installed x d n) (u : k+4≤n) :
    sample x d (k+1)=(!sample x d k) := by
  have m : Installed (run x (16*k)) (d+123*↑k) 4 := by
    rw [Installed,←run_add,show 16*k+16*4=16*(k+4) by omega,
      show d+123*↑k+123*↑(4:Nat)=d+123*↑(k+4:Nat) by omega]
    exact through h u
  have l := consecutive m
  rw [←run_add,show 16*k+16=16*(k+1) by omega,
    show d+123*↑k+231=d+123*↑(k+1:Nat)+108 by omega] at l
  exact l

theorem parity (h : Installed x d n) (u : k+3≤n) :
    sample x d k=(if k%2=0 then x (d+108) else !x (d+108)) := by
  induction k with
  | zero => simp [sample,run]
  | succ k ih =>
    rw [alternates h (by omega),ih (by omega)]
    split <;> split <;> first | omega | simp

end Interrupt
end Rule30.Coupler
