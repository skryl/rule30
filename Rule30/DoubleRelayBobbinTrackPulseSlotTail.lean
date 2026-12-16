import Rule30.DoubleRelayBobbinTrackPulseSlotAlarm

/-! Once the last operation has passed, the whole western half is
alternating. Synchronization on 010 pulls this texture back to the
initial row with a bounded loss. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

def alt (k : Nat) := decide (k%2=0)
def Tail (x : Row) (m : Nat) := ∀k,m≤k → x (-↑k)=alt k

private theorem sync (x : Row) (j : Int) (a : step x (j+1)=false)
    (b : step x (j+2)=true) (c : step x (j+3)=false) : x j=true := by
  rw [step,show j+1-1=j by omega,show j+1+1=j+2 by omega] at a
  rw [step,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at b
  rw [step,show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at c
  exact (by decide : ∀p q r s t,localRule p q r=false → localRule q r s=true →
    localRule r s t=false → p=true) _ _ _ _ _ a b c

theorem back {x : Row} {m : Nat} (h : Tail (step x) m) : Tail x (m+4) := by
  have e (k : Nat) (l : m+3≤k) (a : k%2=0) : x (-↑k)=true := by
    apply sync
    · rw [show -(↑k:Int)+1= -↑(k-1) by omega,h _ (by omega),alt,decide_eq_false (by omega)]
    · rw [show -(↑k:Int)+2= -↑(k-2) by omega,h _ (by omega),alt,decide_eq_true (by omega)]
    rw [show -(↑k:Int)+3= -↑(k-3) by omega,h _ (by omega),alt,decide_eq_false (by omega)]
  intro k l
  by_cases v : k%2=0
  · rw [e _ (by omega) v,alt,decide_eq_true v]
  have g := h (k-1) (by omega)
  rw [alt,decide_eq_true (by omega),step,e _ (by omega) (by omega),
    show -(↑(k-1):Int)-1= -↑k by omega,localRule,Bool.true_or] at g
  rw [alt,decide_eq_false v]
  cases b : x (-↑k) <;> simp_all only [Bool.true_xor,Bool.not_true,Bool.false_eq_true]

theorem rewind {x : Row} {t m : Nat} (h : Tail (run x t) m) : Tail x (m+4*t) := by
  induction t generalizing m with
  | zero => exact h
  | succ t ih =>
    rw [show m+4*(t+1)=m+4+4*t by omega]
    exact ih (back h)

variable {p : Plan} {T : Nat}

theorem still (z : ∀i,T≤i → p.clock i=true) (k t : Nat) (l : T≤t) :
    p.west k t=alt k := by
  match k with
  | 0 => exact z _ l
  | 1 =>
    rw [Plan.west,z _ l,z _ (by omega)]
    rfl
  | k+2 =>
    rw [Plan.west,still z _ _ (by omega),still z _ _ l,still z _ _ l]
    by_cases a : k%2=0
    · simp [alt,a,show (k+2)%2=0 by omega,show (k+1)%2≠0 by omega,localRule]
    simp [alt,a,show (k+2)%2≠0 by omega,show (k+1)%2=0 by omega,localRule]

theorem material {x : Row} {w : Stock} {N : Nat} (g : (plan w).Installed x)
    (z : ∀n,N≤n → w n=none) : Tail x (2000*N) := by
  have e (s : Nat) (l : 500*N≤s) : (plan w).clock s=true := by
    cases a : (plan w).clock s with
    | true => rfl
    | false =>
      have no (i : Nat) (u : s≤i+8) (m : (plan w).ask i=true) : False := by
        obtain ⟨n,q,k,h,v,rfl⟩ := (ask w _).mp m
        have := small v
        unfold start at u
        rw [z n (by omega)] at h
        contradiction
      rcases Plan.fire.mp a with h|⟨i,_,h,rfl⟩
      · exact False.elim (no s (by omega) h)
      exact False.elim (no i (by omega) h)
  rw [show 2000*N=0+4*(500*N) by omega]
  apply rewind
  intro k _
  exact ((Plan.ordinary _ _).actual g _ k).trans (still e _ _ (Nat.le_refl _))

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
