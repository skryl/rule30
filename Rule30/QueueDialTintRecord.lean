import Rule30.QueueDialTintStation

/-! A setup pass masks sites strictly east of its first discrepancy.
Every surviving signal now occurs at an odd multiple of a power of
two above the setup scale. A single latch per site records whether
that site has ever sent such a signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

/-- Retain the state of the outgoing comparison flag at setup. -/
def enabled (m : Nat) := !Wake.carry p w (Wake.seedTime p w) (m+1)

def flash (s m : Nat) := decide (Wake.seedTime p w≤s) && enabled p w m && signal p w s m

def past (m : Nat) : Nat → Bool
  | 0 => false
  | s+1 => past m s || flash p w s m

theorem mask (m : Nat) : enabled p w m=true ↔ depth p w 0≤m := by
  let q := meter p w
  let j := rank p w 0
  have a : Rightmost (q.row (Wake.seedTime p w)) q.x (-1-↑(depth p w 0)) := by
    rw [base,atRank];exact q.change _
  rw [enabled,show ∀v : Bool,(!v)=true ↔ v=false by decide]
  constructor
  · intro e
    apply Nat.le_of_not_gt
    intro h
    have g : Wake.carry p w (Wake.seedTime p w) (m+1)=true :=
      (Wake.correct p w _ _ (Wake.fits p w)).mpr fun i l => a.2 i (by omega)
    rw [e] at g;contradiction
  intro l
  apply Bool.eq_false_iff.mpr
  intro h
  exact a.1 ((Wake.correct p w _ _ (Wake.fits p w)).mp h _ (by omega))

theorem atLeast (s m : Nat) (l : Wake.size p w≤s)
    (g : depth p w 0≤m) (h : signal p w s m=true) : power p w 0 ∣ s := by
  let q := meter p w
  let j := rank p w 0
  have a := (hit p w s m l).mp h
  have b := q.period 0 s j
  rw [Nat.zero_add,q.zero,q.band] at b
  apply b.mp
  intro i u _
  change (meter p w).tap (rank p w 0)<i at u
  rw [←atRank] at u
  exact a.2 _ (by omega)

theorem scaled (i : Nat) : power p w i=power p w 0*2^i := by
  rw [power,power,rank,rank,Nat.add_zero,Nat.pow_add]

theorem tagged (s m : Nat) :
    flash p w s m=true ↔ ∃i d,s=power p w i*(2*d+1) ∧ m=depth p w i := by
  rw [flash,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,mask]
  constructor
  · rintro ⟨⟨e,g⟩,h⟩
    obtain ⟨k,y⟩ := atLeast p w s m (Nat.le_trans (Wake.fits p w) e) g h
    have z : 0<k := by
      by_cases a : k=0
      · rw [a,Nat.mul_zero] at y
        rw [base] at e
        have := positive p w 0
        omega
      omega
    obtain ⟨i,d,r⟩ := Ruler.decompose k z
    have f : s=power p w i*(2*d+1) := by rw [scaled,Nat.mul_assoc,←r,y]
    exact ⟨i,d,f,(pulse p w _ _ _ _ f).mp h⟩
  rintro ⟨i,d,f,rfl⟩
  have u : power p w i≤s := f ▸ Nat.le_mul_of_pos_right _ (by omega)
  have a : depth p w 0≤depth p w i := by
    cases i
    · exact Nat.le_refl _
    exact Nat.le_of_lt (ordered p w (by omega))
  exact ⟨⟨ready p w i s u,a⟩,(pulse p w _ _ _ _ f).mpr rfl⟩

theorem marked (m s : Nat) :
    past p w m s=true ↔ ∃i,power p w i<s ∧ m=depth p w i := by
  induction s with
  | zero => simp [past]
  | succ s ih =>
    rw [past,Bool.or_eq_true,ih,tagged]
    constructor
    · rintro (⟨i,l,e⟩|⟨i,d,g,e⟩)
      · exact ⟨i,by omega,e⟩
      have u : power p w i≤s := g ▸ Nat.le_mul_of_pos_right _ (by omega)
      exact ⟨i,by omega,e⟩
    rintro ⟨i,l,e⟩
    by_cases f : power p w i<s
    · exact .inl ⟨i,f,e⟩
    exact .inr ⟨i,0,by simp;omega,e⟩

theorem strict {i j : Nat} (h : depth p w i=depth p w j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := ordered p w l;omega
  · exact l
  have := ordered p w l;omega

theorem first (s i : Nat) :
    past p w (depth p w i) s=true ↔ power p w i<s := by
  rw [marked]
  constructor
  · rintro ⟨j,h,g⟩;rwa [strict p w g]
  exact fun h => ⟨i,h,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
