import Rule30.CompassBellApertureSevenWellLog

namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (Controls)

def signal (j : Nat → Nat) (v : Controls) (i : Nat) : Bool :=
  (List.range (i+1)).any (fun n => j n==i && v n)

variable {P : Profile}

def play (σ : Engine P) (d : Controls) (a : Config σ) : Nat → Config σ
  | 0 => a
  | i+1 =>
    let x := play σ d a i
    choose σ (decide (x.phase=port σ true)) (d i) x

variable {u w : Nat → Nat} {v : Controls} {n i : Nat}

theorem lower (u w : Nat → Nat) (n : Nat) : n≤times u w n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [times];omega

theorem increasing (h : n<i) : stamp u w n<stamp u w i :=
  Nat.lt_of_lt_of_le (later _ _ h) (interval _ _ _).1

theorem window (k : Nat) (l : times u w n≤i) (r : i<times u w (n+1))
    (h : stamp u w k=i) : k=n := by
  by_cases e : k=n
  · exact e
  by_cases q : k<n
  · have := later u w q;omega
  have g : n+1≤k := by omega
  by_cases a : n+1=k
  · have := (interval u w k).1;rw [a] at r;omega
  have p := later u w (show n+1<k by omega)
  have := (interval u w (n+1)).1
  have := (interval u w k).1
  omega

theorem onSlot (l : times u w n≤i) (r : i<times u w (n+1)) (v : Controls) :
    signal (stamp u w) v i=true ↔ stamp u w n=i ∧ v n=true := by
  simp only [signal,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,_,h,g⟩
    have t := window k l r h;subst k
    exact ⟨h,g⟩
  rintro ⟨h,g⟩
  exact ⟨n,by have := lower u w n;omega,h,g⟩

variable {σ : Engine P} {a b c : Config σ} {d : Controls}

theorem coast (h : play σ d a i=b) (g : (scanner σ).Clear b n c)
    (p : ∀ k<n,d (i+k)=false) :
    play σ d a (i+n)=c ∧ ∀ j,i≤j → j<i+n → ¬(scanner σ).Mark (play σ d a j) := by
  induction g generalizing i with
  | nil => exact ⟨h,by intro;omega⟩
  | more x y ih =>
    rename_i x0 m x1
    have k : play σ d a (i+1)=CTS.next x0 := by
      rw [play,h,choose,if_neg (by rw [show d i=false from p 0 (by omega)];decide)]
    obtain ⟨l,z⟩ := ih k (fun j u => by rw [show i+1+j=i+(j+1) by omega];exact p _ (by omega))
    rw [show i+(m+1)=i+1+m by omega]
    refine ⟨l,?_⟩
    intro j u q
    by_cases f : j=i
    · rw [f,h];exact x
    exact z _ (by omega) q

theorem signalAt (u w : Nat → Nat) (v : Controls) (n : Nat) :
    signal (stamp u w) v (stamp u w n)=v n := by
  rw [Bool.eq_iff_iff,onSlot (interval _ _ _).1 (interval _ _ _).2]
  simp

theorem Fires.choice {b : Bool} {x : Config σ} (h : Fires σ b x) :
    decide (x.phase=port σ true)=b := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,←h.mark,Tag.Table.Mark]
  exact (and_iff_left h.2.1).symm

end Rule30.Watched.Control.Seven.Edge.Well
