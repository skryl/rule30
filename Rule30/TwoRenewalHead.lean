import Rule30.TwoRenewalPatch

/-!
Arithmetic clocks need no prelude when the initial values are
already inside their reload ranges. In particular, a and b at
the start give a single pulse encoding lcm(a+1,b+1). The two
literal schedules are assembled separately.
-/
namespace Rule30.Two.Renewal
open Feedback.Five.Latch.Once (pulse)

theorem phased (a x : Nat) : Repeats (due a x) (x-a) (a+1) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro n h
  by_cases b : x≤n
  · exact (regular _ _).step _ b
  rw [Bool.eq_iff_iff,marks,marks]
  refine iff_of_false (fun q => ?_) (fun q => b q.1)
  have := Nat.le_of_dvd (show 0<n+(a+1)-x by omega) q.2
  omega

def horizon (a b x y : Nat) := budget (x-a) (y-b) (a+1) (b+1)

def moving (a b x y : Nat) := install (due a x) (due b y) (horizon a b x y)
def station (a b x y : Nat) := fixed (due a x) (due b y) (horizon a b x y)

theorem report (a b x y t : Nat) :
    pulse ((moving a b x y).row []) t ↔ ∃ i, t=52*i+26 ∧ First (due a x) (due b y) i :=
  periodic (phased _ _) (phased _ _) _

theorem detects (a b x y : Nat) :
    (∃ t, pulse ((moving a b x y).row []) t) ↔
      Halts (step Source.table) (stopped Source.table) (Source.start a b x y) := by
  rw [Source.halts]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,p⟩ := (report _ _ _ _ _).mp h
    exact ⟨i,p⟩
  rintro ⟨i,p⟩
  exact ⟨_,(report _ _ _ _ _).mpr ⟨i,rfl,p⟩⟩

theorem fixed_site (a b x y t : Nat) :
    Feedback.Five.detector.fires (run ((station a b x y).row []) t) ↔
      t=date (horizon a b x y) ∧
      Halts (step Source.table) (stopped Source.table) (Source.start a b x y) := by
  rw [station,alarm,Source.halts]
  exact and_congr_right fun _ => ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,
    fun ⟨i,h⟩ => ⟨i,(phased a x).bound (phased b y) h,h⟩⟩

theorem count (a b : Nat) : horizon a b a b=(a+1)*(b+1) := by simp [horizon,budget]

theorem product (a b t : Nat) :
    pulse ((moving a b a b).row []) t ↔ t+26=52*Nat.lcm (a+1) (b+1) := by
  rw [report]
  constructor
  · rintro ⟨i,l,h⟩
    rw [first_period] at h
    omega
  intro l
  have h := lcm_positive a b
  exact ⟨Nat.lcm (a+1) (b+1)-1,by omega,(first_period _ _ _).mpr (by omega)⟩

theorem coprime (a b t : Nat) (h : Nat.gcd (a+1) (b+1)=1) :
    pulse ((moving a b a b).row []) t ↔ t+26=52*((a+1)*(b+1)) := by
  have e := Nat.gcd_mul_lcm (a+1) (b+1)
  rw [h,Nat.one_mul] at e
  rw [product,e]

theorem clock (a b i : Nat) (h : i<(a+1)*(b+1)) :
    let x := (moving a b a b).row []
    (run x (52*i) (-24*i-1)=true ↔ a+1 ∣ i+1) ∧
    (run x (52*i+26) (-24*i-13)=true ↔ b+1 ∣ i+1) := by
  obtain ⟨u,v⟩ := wires (live (due a a) (due b b) _) h
  dsimp only
  rw [moving,count,exact_row,u,v,marks,marks,cyclic,cyclic]
  exact ⟨Iff.rfl,Iff.rfl⟩

def mark (p k : Nat) := p*(k+1)-1

theorem marks_count (a n i : Nat) :
    i<(a+1)*n ∧ due a a i=true ↔ ∃ k, k<n ∧ i=mark (a+1) k := by
  rw [marks,cyclic]
  constructor
  · rintro ⟨l,k,e⟩
    cases k
    · simp at e
    rename_i k
    have c := Nat.le_of_mul_le_mul_left (show (a+1)*(k+1)≤(a+1)*n by omega) (Nat.succ_pos _)
    exact ⟨k,by omega,by unfold mark;omega⟩
  rintro ⟨k,l,rfl⟩
  have c : (a+1)*(k+1)≤(a+1)*n := Nat.mul_le_mul_left (a+1) l
  have h : 0<(a+1)*(k+1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos k)
  unfold mark
  exact ⟨by omega,k+1,by omega⟩

end Rule30.Two.Renewal
