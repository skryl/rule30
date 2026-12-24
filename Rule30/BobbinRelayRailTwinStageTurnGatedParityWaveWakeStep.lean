import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWake

/-!
A first new delay is exactly a period doubling. The intervening all-low lane removes the OR mask that would otherwise overwrite the bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def changed (x : Row) (o : Int) (p t : Nat) (d : Int) :=
  rail x o (t+p) d != rail x o t d

variable {x : Row} {o d : Int} {T p s : Nat}

theorem law (a : Regular x o (d-2) T p) (b : Regular x o (d-1) T p) (l : T≤s) :
    changed x o p (s+1) d=(changed x o p s d && !rail x o s (d-1)) := by
  have w (t : Nat) : rail x o (t+1) d=
      (rail x o t (d-2) ^^ (rail x o t (d-1) || rail x o t d)) := by
    have u := tick x o t (d-2)
    rw [show d-2+2=d by omega,show d-2+1=d-1 by omega] at u
    exact u
  rw [changed,changed,show s+1+p=s+p+1 by omega,w,w,a s l,b s l]
  cases rail x o s (d-2) <;> cases rail x o s (d-1) <;>
    cases rail x o s d <;> cases rail x o (s+p) d <;> rfl

theorem same (a : Regular x o (d-2) T p) (b : Regular x o (d-1) T p)
    (l : T≤s) (e : changed x o p s d=false) : Regular x o d s p := by
  intro r k
  have c : changed x o p r d=false := by
    induction k with
    | refl => exact e
    | step l' ih => rw [law a b (Nat.le_trans l l'),ih,Bool.false_and]
  simpa [changed] using c

theorem openLane (a : Regular x o (d-2) T p) (b : Regular x o (d-1) T p)
    (l : 0<p) (h : changed x o p (T+p) d=true) :
    ∀r≥T,rail x o r (d-1)=false := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro g
    by_cases k : r<T+p
    · cases j : rail x o r (d-1) with
      | false => rfl
      | true =>
        have z : changed x o p (r+1) d=false := by
          rw [law a b g,j];simp
        have v := same a b (by omega) z (T+p) (by omega)
        simp [changed,v] at h
    have v := b (r-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    exact v.trans (ih (r-p) (by omega) (by omega))

theorem two (a : Regular x o (d-2) T p) (b : Regular x o (d-1) T p) (l : 0<p) :
    Regular x o d (T+p) p ∨ Toggle x o d (T+p) p := by
  cases h : changed x o p (T+p) d with
  | false => exact Or.inl (same a b (by omega) h)
  | true =>
    have y := openLane a b l h
    right
    intro t u
    have g : changed x o p t d=true := by
      induction u with
      | refl => exact h
      | step l' ih => rw [law a b (Nat.le_trans (Nat.le_add_right _ _) l'),y _ (Nat.le_trans (Nat.le_add_right _ _) l'),ih];rfl
    refine ⟨?_,y t (by omega)⟩
    unfold changed at g
    cases e : rail x o (t+p) d <;> cases f : rail x o t d <;> simp [e,f] at g ⊢

theorem delay {r : Nat} (a : Regular x o d T p) (l : T≤r) : Regular x o d r p :=
  fun t g => a t (Nat.le_trans l g)

theorem regularTwice (a : Regular x o d T p) : Regular x o d T (2*p) := by
  intro t l
  rw [Nat.two_mul,←Nat.add_assoc,a _ (by omega),a _ l]

theorem restored (a : Toggle x o d T p) : Regular x o d T (2*p) := by
  intro t l
  rw [Nat.two_mul,←Nat.add_assoc,(a _ (by omega)).1,(a _ l).1,Bool.not_not]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
