import Rule30.DoubleRelayBobbinTrackHeddlePace

/-! Three independent input sites control successive inter-contact
distances on the open side of a stationary Heddle receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
open Packet
set_option Elab.async false

abbrev Data := Fin 3 → Bool

def site (j : Fin 3) : Int :=
  match j.val with
  | 0 => 11
  | 1 => 17
  | _ => 25

def gap (b : Bool) : Nat := if b then 2 else 3

def turn (v : Data) : Nat → Nat
  | 0 => 0
  | k+1 => turn v k + gap (v ⟨k%3,by omega⟩)

def date (v : Data) (k : Nat) := 11*turn v k+3

def payload (v : Data) :=
  0x3d598c9abb0130edc9575e4931e/4 ||| ((v 0).toNat <<< 9) |||
    ((v 1).toNat <<< 15) ||| ((v 2).toNat <<< 23)

def board (east : Row) (v : Data) := Settle.patch 104 (payload v) east

theorem held (east : Row) (v : Data) : Hold.Safe (board east v) true :=
  by
    apply Hold.high (Settle.launched ..).1
    all_goals simp only [board,Settle.patch,install,payload]
    all_goals cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

theorem read (east : Row) (v : Data) (j : Fin 3) :
    board east v (site j)=v j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [board,Settle.patch,install,payload,site] <;>
    cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem bit (b : Bool) (n k : Nat) (l : n≠k) :
    (b.toNat <<< n).testBit k=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : k<n
  · simp [show ¬k≥n by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show b.toNat<2^1 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (show 1≤k-n by omega)))]
  simp

theorem common (east : Row) (v w : Data) (i : Int) (a : ∀j,i≠site j) :
    board east v i=board east w i := by
  have a0 : i≠11 := a 0
  have a1 : i≠17 := a 1
  have a2 : i≠25 := a 2
  simp only [board,Settle.patch,install,payload,Nat.testBit_or,
    bit _ _ _ (show 9≠(i-2).toNat by omega),
    bit _ _ _ (show 15≠(i-2).toNat by omega),
    bit _ _ _ (show 23≠(i-2).toNat by omega)]

theorem next (v : Data) (j : Fin 3) :
    turn v (j.val+1)=turn v j.val + gap (v j) := by
  rw [turn,show (⟨j.val%3,by omega⟩ : Fin 3)=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]

theorem bounds (v : Data) (k : Nat) : 2*k≤turn v k ∧ turn v k≤3*k := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [turn,gap]
    split <;> omega

private def bits (a b c : Bool) : Data := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

private def packed (v : Data) (n : Nat) :=
  let z := Settle.rounds (payload v) n
  z.testBit 3=false ∧ z.testBit 4=false

private instance (v : Data) (n : Nat) : Decidable (packed v n) := by
  unfold packed
  infer_instance

private theorem checked : ∀a b c : Bool,∀n : Fin 10,let v := bits a b c
    n.val≤turn v 3 → (packed v n.val ↔
      n.val=turn v 0 ∨ n.val=turn v 1 ∨ n.val=turn v 2 ∨ n.val=turn v 3) := by
  decide +kernel

theorem schedule (east : Row) (v : Data) (n : Nat) (l : n≤turn v 3) :
    contact (board east v) n ↔ ∃k, k≤3 ∧ n=turn v k := by
  have u := (bounds v 3).2
  have f := checked (v 0) (v 1) (v 2) ⟨n,by omega⟩
  have e : bits (v 0) (v 1) (v 2)=v := by
    funext j
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl
  rw [e] at f
  have g := f l
  have p := Settle.throughRounds (held east v).1
    (Settle.launched 104 (payload v) east).2 n 5 (by omega)
  dsimp only [packed] at g
  rw [p 3 (by decide),p 4 (by decide)] at g
  rw [show contact (board east v) n ↔ _ from g]
  constructor
  · rintro (z|z|z|z)
    · exact ⟨0,by decide,z⟩
    · exact ⟨1,by decide,z⟩
    · exact ⟨2,by decide,z⟩
    exact ⟨3,by decide,z⟩
  rintro ⟨k,d,rfl⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> simp

theorem trace (east : Row) (v : Data) (t : Nat) (l : t≤date v 3) :
    signal (board east v) t ↔ ∃k, k≤3 ∧ t=date v k := by
  unfold date at *
  rw [report (held east v),schedule east v _ (by omega)]
  constructor
  · rintro ⟨a,k,b,c⟩
    exact ⟨k,b,by omega⟩
  rintro ⟨k,b,c⟩
  exact ⟨by omega,k,b,by omega⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
