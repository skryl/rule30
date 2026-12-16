import Rule30.DoubleRelayBobbinTrackHeddleSettleAlarm

/-! Four independent sites on an otherwise common row. The first
zero selects a date, with no instruction or schedule on the west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
open Packet
set_option Elab.async false
set_option exponentiation.threshold 1024

abbrev Data := Fin 4 → Bool

def site (j : Fin 4) : Int :=
  match j.val with
  | 0 => 300
  | 1 => 429
  | 2 => 565
  | _ => 744

def turn (j : Fin 4) : Nat :=
  match j.val with
  | 0 => 77
  | 1 => 125
  | 2 => 191
  | _ => 231

def Live (v : Data) (j : Fin 4) := ∀i : Fin 4, i.val<j.val → v i=true
def Fire (v : Data) (n : Nat) := ∃j, Live v j ∧ v j=false ∧ turn j<n

instance (v : Data) (j : Fin 4) : Decidable (Live v j) := by unfold Live;infer_instance
theorem four (f : Fin 4 → Prop) :
    (∃j, f j) ↔ (f 0 ∨ f 1 ∨ f 2 ∨ f 3) := by
  constructor
  · rintro ⟨j,g⟩
    have l := j.isLt
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [g]
  rintro (g|g|g|g)
  · exact ⟨0,g⟩
  · exact ⟨1,g⟩
  · exact ⟨2,g⟩
  exact ⟨3,g⟩

instance (v : Data) (n : Nat) : Decidable (Fire v n) :=
  decidable_of_iff _ (four (fun j => Live v j ∧ v j=false ∧ turn j<n)).symm

def mode (v : Data) (n : Nat) : Settle.Stage :=
  if Fire v n then .held else if Fire v (n+1) then .rise else .wait

def payload (v : Data) :=
  0x219f70997a/4 ||| ((v 0).toNat <<< 298) ||| ((v 1).toNat <<< 427) |||
  ((v 2).toNat <<< 563) ||| ((v 3).toNat <<< 742)

def board (east : Row) (v : Data) := Settle.patch 2806 (payload v) east

theorem ready (east : Row) (v : Data) : Ready (board east v) :=
  (Settle.launched ..).1

private theorem bit (b : Bool) (n k : Nat) : (b.toNat <<< n).testBit k =
    if n=k then b else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : n=k
  · subst k
    cases b <;> simp
  by_cases l : k<n
  · simp [h,show ¬k≥n by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show b.toNat<2^1 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (show 1≤k-n by omega)))]
  simp [h]

theorem read (east : Row) (v : Data) (j : Fin 4) :
    board east v (site j)=v j := by
  have l := j.isLt
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    simp only [board,Settle.patch,install,payload,Nat.testBit_or,bit] <;>
    simp [site] <;> intro h <;> contradiction

theorem common (east : Row) (v w : Data) (i : Int) (a : ∀j,i≠site j) :
    board east v i=board east w i := by
  have a0 : i≠300 := a 0
  have a1 : i≠429 := a 1
  have a2 : i≠565 := a 2
  have a3 : i≠744 := a 3
  simp only [board,Settle.patch,install,payload,Nat.testBit_or,bit]
  simp [show 298≠(i-2).toNat by omega,show 427≠(i-2).toNat by omega,
    show 563≠(i-2).toNat by omega,show 742≠(i-2).toNat by omega]

private theorem before (east : Row) (v : Data) (t : Nat) (i : Int) (a : i+↑t<300) :
    run (board east v) t i=run (Settle.board east false) t i := by
  induction t generalizing i with
  | zero =>
    simp only [run,board,Settle.board,Settle.patch,install,payload,Nat.testBit_or,bit]
    simp [show 298≠(i-2).toNat by omega,show 427≠(i-2).toNat by omega,
      show 563≠(i-2).toNat by omega,show 742≠(i-2).toNat by omega,
      show i<2808 by omega,show i<1037 by omega]
    rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem early (east : Row) (v : Data) {t : Nat} (l : t<88) :
    run (board east v) t 2=Hold.out false t := by
  rw [before _ _ _ _ (by omega),Settle.trace,Settle.panel,if_pos (Or.inr (by omega))]

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
