import Rule30.CompassBellApertureSevenWellSequence

namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (unedited out)

variable {σ : Scheme}

theorem ordinary (σ : Scheme) (b : Bool) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
    let y := iterateSource CTS.next (initial σ b)
    let s := Spring.initial σ.gate b
    (∀ n,Fires σ (out s n) (y (j n))) ∧
    (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ out s n=true) := by
  obtain ⟨j,h,lag,t⟩ := schedule σ b unedited
  have e : observed σ.gate b unedited=out (Spring.initial σ.gate b) := by
    funext n
    unfold observed unedited
    rw [Spring.block_eq,←run_add]
    rfl
  dsimp only at t
  rw [playNext,e] at t
  exact ⟨j,h,lag,t⟩

theorem marks (g : Twist.Command) (b : Bool) :
    let σ := setup g
    let y := iterateSource CTS.next (initial σ b)
    let s := Spring.initial g b
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
      (∀ n,(y (j n)).tape.head?=some true ∧ (y (j n)).phase.val=(out s n).toNat) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ out s n=true) := by
  obtain ⟨j,h,lag,t,q⟩ := ordinary (setup g) b
  exact ⟨j,h,lag,fun n => ⟨(t n).2.1,(congrArg Fin.val (t n).1).trans (portNumber _ _)⟩,q⟩

theorem requests (b : Bool) (k : Nat) :
    let σ := setup Spring.swap
    let y := iterateSource CTS.next (initial σ b)
    ∃ i j,k≤i ∧ i<j ∧ (scanner σ).Mark (y i) ∧
      (y j).phase.val=0 ∧ (y j).tape.head?=some true := by
  let s := Spring.initial Spring.swap b
  obtain ⟨j,h,_,t,q⟩ := marks Spring.swap b
  have l (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => have := h n (n+1) (by omega);omega
  suffices m : ∃ n,k≤n ∧ out s n=true by
    obtain ⟨n,u,v⟩ := m
    have w : out s (n+1)=false := by rw [Spring.oscillation,v];rfl
    exact ⟨j n,j (n+1),Nat.le_trans u (l n),h _ _ (by omega),(q _).mpr ⟨n,rfl,v⟩,
      (t _).2.trans (by rw [w];rfl),(t _).1⟩
  cases e : out s k with
  | true => exact ⟨k,Nat.le_refl _,e⟩
  | false => exact ⟨k+1,by omega,by rw [Spring.oscillation,e];rfl⟩

end Rule30.Watched.Control.Seven.Edge.Well
