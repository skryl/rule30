import Rule30.CompassBellApertureSevenWellFresh

/-!
Join the successive measured visits into one stream indexed
by binary CTS steps. All marked positions, including any before
the first observed instruction, are covered by the equivalence.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (Controls)

variable {P : Profile} {σ : Engine P} {v w : Controls} {c : Nat → Config σ}

theorem ledgerFrames {period : Nat} (z : ∀ n,Visit σ (w n) (v n) (c n) (c (n+1)))
    (slow : ∀ n,2^(period*n)≤(z n).lead) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
    (∀ n,j n+2^(period*(n+1))<j (n+1)) ∧
    let y := play σ (signal j v) (c 0)
    (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧ y (t n)=c n) ∧
    (∀ n,Fires σ (w n) (y (j n))) ∧
    (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ w n=true) := by
  let u n := (z n).lead
  let r n := (z n).rest
  let t := times u r
  let j := stamp u r
  let y := play σ (signal j v) (c 0)
  have span (n : Nat) : j n+1+r n=t (n+1) := rfl
  have off (n : Nat) {i : Nat} (l : t n≤i) (p : i<t (n+1)) (q : i≠j n) :
      signal j v i=false :=
    Bool.eq_false_iff.mpr fun g => q ((onSlot l p v).mp g).1.symm
  have follow (n : Nat) (h : y (t n)=c n) :
      y (t (n+1))=c (n+1) ∧ Fires σ (w n) (y (j n)) ∧
      ∀ i,t n≤i → i<t (n+1) → (scanner σ).Mark (y i) → j n=i := by
    have l : t n≤j n ∧ j n<t (n+1) := interval _ _ _
    have a : t n+u n=j n := rfl
    have g : ∀ k<(z n).lead,signal j v (t n+k)=false := by
      intro k kw
      change k<u n at kw
      exact off n (by omega) (by omega) (by omega)
    obtain ⟨p,x⟩ := coast h (z n).before g
    have p : y (j n)=(z n).head := p
    have q : y (j n+1)=choose σ (w n) (v n) (z n).head := by
      rw [show y (j n+1)=choose σ (decide ((y (j n)).phase=port σ true))
          (signal j v (j n)) (y (j n)) by rfl,p,(z n).trigger.choice,signalAt]
    have f : ∀ k<(z n).rest, signal j v (j n+1+k)=false := by
      intro k kw
      change k<r n at kw
      exact off n (by omega) (by rw [←span];omega) (by omega)
    obtain ⟨e,m⟩ := coast q (z n).after f
    refine ⟨e,by rw [p];exact (z n).trigger,?_⟩
    intro i b d v
    by_cases left : i<j n
    · exact False.elim (x i b left v)
    by_cases right : j n<i
    · exact False.elim (m i right d v)
    omega
  have every (n : Nat) : y (t n)=c n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (follow n ih).1
  have fires (n : Nat) : Fires σ (w n) (y (j n)) := (follow n (every n)).2.1
  have lag (n : Nat) : j n+2^(period*(n+1))<j (n+1) := by
    have l : j n<t (n+1) := (interval u r n).2
    have m : 2^(period*(n+1))≤u (n+1) := slow _
    change _<t (n+1)+u (n+1)
    omega
  refine ⟨j,fun _ _ h => increasing h,lag,⟨t,fun n => ⟨(interval u r n).1,(interval u r n).2,every n⟩⟩,fires,?_⟩
  intro i
  change (scanner σ).Mark (y i) ↔ _
  constructor
  · intro a
    obtain ⟨n,l,d⟩ := includes u r i
    have q := (follow n (every n)).2.2 i l d a
    exact ⟨n,q,(fires n).mark.mp (by rw [q];exact a)⟩
  rintro ⟨n,rfl,f⟩
  exact (fires n).mark.mpr f

theorem ledger (z : ∀ n,Visit σ (w n) (v n) (c n) (c (n+1)))
    (slow : ∀ n,2^(560*n)≤(z n).lead) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
    (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
    let y := play σ (signal j v) (c 0)
    (∀ n,Fires σ (w n) (y (j n))) ∧
    (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ w n=true) := by
  obtain ⟨j,h,f,_,t,q⟩ := ledgerFrames (period:=560) z slow
  exact ⟨j,h,f,t,q⟩

def observed (g : Twist.Command) (b : Bool) (v : Controls) (n : Nat) :=
  run (Spring.block (Spring.initial g b) v n) 28 (Spring.tap n)

theorem schedule (σ : Scheme) (b : Bool) (v : Controls) :
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
    (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
    let y := play σ (signal j v) (initial σ b)
    (∀ n,Fires σ (observed σ.gate b v n) (y (j n))) ∧
    (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ observed σ.gate b v n=true) := by
  obtain ⟨c,e,h,⟨z⟩⟩ := linkedAll σ b v
  have l : observed σ.gate b v=Spring.expect σ.gate b v := by
    funext n
    have a := (h n).read
    rw [FeedRail.moved,FeedRail.shift,show (↑(150*n:Nat):Int)=150*n by omega] at a
    exact a
  rw [←e,l]
  exact ledger z (fun n => (h n).wait (z n))

end Rule30.Watched.Control.Seven.Edge.Well
