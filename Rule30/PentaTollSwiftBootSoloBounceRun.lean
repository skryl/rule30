import Rule30.PentaTollSwiftBootSoloBounceFIFO

/-! Exact gaps between reversals on the shorter two-counter
receiver. A finite ordered prefix suffices to locate all reports
through the corresponding number of episodes. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def gap (b : Nat) := 2+Transfer.width (b+1) 0*(b+1)
def date (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => date b n + gap (b+n)
def report (x : Trace) (j k : Nat) :=
  alarm x j=true ∧ ∀i,0<i → i<k → alarm x (j+i)=false

theorem duration (b : Nat) : gap b=2+(b+1)*(b+5) := by
  rw [gap,Nat.mul_comm]
  simp [Transfer.width,Nat.add_assoc]

theorem large (b : Nat) : b+7≤gap b := by
  rw [gap,Nat.mul_succ]
  unfold Transfer.width
  omega

theorem after (b n : Nat) : n≤date b n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := large (b+n)
    rw [date]
    omega

variable {x : Trace} {j a b n : Nat}

theorem sweep (h : Live x) (t : phase x j=false) (l : n≤a)
    (v : Valid x j (Transfer.word a b) (Transfer.width a b*n)) :
    let k := Transfer.width a b*n
    phase x (j+k)=false ∧ pending x j (Transfer.word a b) k=Transfer.word (a-n) (b+n) ∧
      ∀i,i<k → alarm x (j+i)=false := by
  induction n generalizing j a b with
  | zero => exact ⟨t,rfl,fun i l=>by simp at l⟩
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.mul_succ,Nat.add_comm _ (Transfer.width (a+1) b),split] at v
      obtain ⟨f,g⟩ := v
      obtain ⟨u,m,r⟩ := transfer h t f
      have k : Transfer.width (a+1) b*n=Transfer.width a (b+1)*n := by rw [Transfer.length]
      rw [m,k] at g
      obtain ⟨w,y,z⟩ := ih u (by omega) g
      dsimp only
      rw [Nat.mul_succ,Nat.add_comm _ (Transfer.width (a+1) b),←Nat.add_assoc,compose,m,k,
        Nat.succ_sub_succ_eq_sub,show b+(n+1)=b+1+n by omega]
      refine ⟨w,y,?_⟩
      intro i p
      by_cases c : i<Transfer.width (a+1) b
      · exact r _ c
      rw [show j+i=j+Transfer.width (a+1) b+(i-Transfer.width (a+1) b) by omega]
      exact z _ (by omega)

theorem episode (h : Live x) (t : phase x j=false) (v : Valid x j (Transfer.word 0 b) (gap b)) :
    phase x (j+gap b)=false ∧ pending x j (Transfer.word 0 b) (gap b)=Transfer.word 0 (b+1) ∧
      report x j (gap b) := by
  rw [gap,split] at v
  obtain ⟨f,g⟩ := v
  obtain ⟨a,m,r,s⟩ := reverse h t f
  rw [m] at g
  obtain ⟨w,y,z⟩ := sweep h a (Nat.le_refl _) g
  rw [Nat.sub_self,Nat.zero_add] at y
  rw [gap,←Nat.add_assoc,compose,m]
  refine ⟨w,y,r,?_⟩
  intro i l u
  by_cases e : i=1
  · rw [e];exact s
  rw [show j+i=j+2+(i-2) by omega]
  exact z _ (by omega)

theorem atDate (h : Live x) (t : phase x j=false)
    (v : Valid x j (Transfer.word 0 b) (date b n)) :
    phase x (j+date b n)=false ∧
      pending x j (Transfer.word 0 b) (date b n)=Transfer.word 0 (b+n) := by
  induction n with
  | zero => exact ⟨t,rfl⟩
  | succ n ih =>
    rw [date,split] at v
    obtain ⟨u,g⟩ := ih v.1
    have f := v.2
    rw [g] at f
    obtain ⟨a,y,_⟩ := episode h u f
    rw [date,←Nat.add_assoc,compose,g,show b+(n+1)=b+n+1 by omega]
    exact ⟨a,y⟩

theorem cadence (h : Live x) (t : phase x j=false)
    (v : Valid x j (Transfer.word 0 b) (date b (n+1))) :
    report x (j+date b n) (gap (b+n)) := by
  rw [date,split] at v
  obtain ⟨u,g⟩ := atDate h t v.1
  have f := v.2
  rw [g] at f
  exact (episode h u f).2.2

theorem two (h : Live x) (v : Valid x 0 (Transfer.word 0 0) 9) :
    alarm x 0=true ∧ (∀i,0<i → i<7 → alarm x i=false) ∧ alarm x 7=true ∧
      pending x 0 (Transfer.word 0 0) 9=Transfer.word 2 0 := by
  rw [show 9=gap 0+2 from rfl,split] at v
  obtain ⟨a,w,p,r⟩ := episode h (initial _) v.1
  have g := v.2
  rw [w] at g
  obtain ⟨_,m,s,_⟩ := reverse h a g
  rw [show 9=gap 0+2 from rfl,compose,w,m]
  refine ⟨p,?_,s,rfl⟩
  intro i l t
  simpa only [Nat.zero_add] using r i l t

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
