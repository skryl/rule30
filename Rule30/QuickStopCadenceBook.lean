import Rule30.QuickStopCadenceCheck

/-! Input bits appear at consecutive sites starting at 51, followed
by one high sentinel and a blank tail. The entries also include finite
input-dependent support and an index for the neutral proof when used. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word)
def number : Word → Nat
  | [] => 1
  | b::w => 2*number w + b.toNat
def word : Nat → Nat → Word
  | 0,_ => []
  | k+1,m => if m<2 then [] else m.testBit 0 :: word k (m/2)
def book : Nat → Nat × Fin 28
  | 1 => (0x40000f1da5a8e,⟨0,by decide⟩)
  | 2 => (0x8005b977a5a8e,⟨0,by decide⟩)
  | 3 => (0xc00338b2a5a8e,⟨0,by decide⟩)
  | 4 => (0x10000bc5aa5a8e,⟨0,by decide⟩)
  | 5 => (0x1400e48d1a5a8e,⟨0,by decide⟩)
  | 6 => (0x180001776a5a8e,⟨17,by decide⟩)
  | 7 => (0x1c0005cf9a5a8e,⟨17,by decide⟩)
  | 8 => (0x20013d4cea5a8e,⟨0,by decide⟩)
  | 9 => (0x2400e779aa5a8e,⟨0,by decide⟩)
  | 10 => (0x2808b74fea5a8e,⟨0,by decide⟩)
  | 11 => (0x2c16d5296a5a8e,⟨0,by decide⟩)
  | 12 => (0x30012e6c9a5a8e,⟨0,by decide⟩)
  | 13 => (0x3400d216fa5a8e,⟨0,by decide⟩)
  | 14 => (0x38136feeaa5a8e,⟨0,by decide⟩)
  | 15 => (0x3c083d602a5a8e,⟨0,by decide⟩)
  | 16 => (0x40fd18c89a5a8e,⟨0,by decide⟩)
  | 17 => (0x446e34fd2a5a8e,⟨0,by decide⟩)
  | 18 => (0x48a2c5099a5a8e,⟨5,by decide⟩)
  | 19 => (0x4d81eb292a5a8e,⟨17,by decide⟩)
  | 20 => (0x50e43aeefa5a8e,⟨0,by decide⟩)
  | 21 => (0x54022cd36a5a8e,⟨0,by decide⟩)
  | 22 => (0x588738686a5a8e,⟨5,by decide⟩)
  | 23 => (0x5c3779bc2a5a8e,⟨17,by decide⟩)
  | 24 => (0x60fd18c89a5a8e,⟨17,by decide⟩)
  | 25 => (0x646e34fd2a5a8e,⟨5,by decide⟩)
  | 26 => (0x68a2c5099a5a8e,⟨8,by decide⟩)
  | 27 => (0x6d81eb292a5a8e,⟨8,by decide⟩)
  | 28 => (0x70e43aeefa5a8e,⟨17,by decide⟩)
  | 29 => (0x74022cd36a5a8e,⟨17,by decide⟩)
  | 30 => (0x788738686a5a8e,⟨8,by decide⟩)
  | 31 => (0x7c3779bc2a5a8e,⟨8,by decide⟩)
  | 32 => (0x8011704f0a5a8e,⟨0,by decide⟩)
  | 33 => (0x840e71ccea5a8e,⟨0,by decide⟩)
  | 34 => (0x882cd31cea5a8e,⟨0,by decide⟩)
  | 35 => (0x8c38d1017a5a8e,⟨0,by decide⟩)
  | 36 => (0x9032a458fa5a8e,⟨0,by decide⟩)
  | 37 => (0x946055021a5a8e,⟨0,by decide⟩)
  | 38 => (0x99f37ced9a5a8e,⟨0,by decide⟩)
  | 39 => (0x9d5b00b8fa5a8e,⟨0,by decide⟩)
  | 40 => (0xa00426abfa5a8e,⟨0,by decide⟩)
  | 41 => (0xa40e1cd4ea5a8e,⟨0,by decide⟩)
  | 42 => (0xab2f67491a5a8e,⟨0,by decide⟩)
  | 43 => (0xae34c8d2aa5a8e,⟨0,by decide⟩)
  | 44 => (0xb22bc6f8fa5a8e,⟨0,by decide⟩)
  | 45 => (0xb43a34a64a5a8e,⟨0,by decide⟩)
  | 46 => (0xb9e1c4ea2a5a8e,⟨0,by decide⟩)
  | 47 => (0xbd0c53f4ea5a8e,⟨0,by decide⟩)
  | 48 => (0xc029b7262a5a8e,⟨0,by decide⟩)
  | 49 => (0xc4076f9c2a5a8e,⟨0,by decide⟩)
  | 50 => (0xc81d6dd86a5a8e,⟨0,by decide⟩)
  | 51 => (0xcc25a9434a5a8e,⟨0,by decide⟩)
  | 52 => (0xd0091a964a5a8e,⟨0,by decide⟩)
  | 53 => (0xd4078b672a5a8e,⟨0,by decide⟩)
  | 54 => (0xd801551b6a5a8e,⟨0,by decide⟩)
  | 55 => (0xdc1863317a5a8e,⟨0,by decide⟩)
  | 56 => (0xe00af673aa5a8e,⟨0,by decide⟩)
  | 57 => (0xe4027bbe1a5a8e,⟨0,by decide⟩)
  | 58 => (0xe8322ceeaa5a8e,⟨0,by decide⟩)
  | 59 => (0xecab6f12fa5a8e,⟨0,by decide⟩)
  | 60 => (0xf02c3a4afa5a8e,⟨0,by decide⟩)
  | 61 => (0xf41a8932fa5a8e,⟨0,by decide⟩)
  | 62 => (0xf80836e89a5a8e,⟨0,by decide⟩)
  | 63 => (0xfc0e25a52a5a8e,⟨0,by decide⟩)
  | _ => (0x40000f1da5a8e,⟨0,by decide⟩)

def seed (w : Word) := (book (number w)).1
def row (w : Word) := seedRow (seed w)
def start (w : Word) := CTS.initial Triplet.program w

theorem bounds (w : Word) : 1≤number w ∧ number w<2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [number,List.length_cons,Nat.pow_succ _ (w.length+1)]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem inverse (w : Word) (k : Nat) (l : w.length≤k) :
    word k (number w)=w := by
  induction k generalizing w with
  | zero =>
    cases w
    · rfl
    simp at l
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have h := bounds w
      rw [number,word,if_neg (by omega),Nat.testBit_zero,show
        (2*number w+b.toNat)/2=number w by cases b <;> simp <;> omega,
        ih w (by simp at l;omega)]
      have q : decide ((2*number w+b.toNat)%2=1)=b := by
        cases b
        · exact decide_eq_false (by simp)
        exact decide_eq_true (by simp)
      rw [q]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
private theorem verify : ∀ j : Fin 63,
    let m := j.val+1
    let item := book m
    item.1 >>> 50=m ∧ trace item.2 9 (start (word 5 m)) item.1=true := by
  decide +kernel

theorem valid {w : Word} (l : w.length≤5) :
    seed w >>> 50=number w ∧ Rel 9 (start w) (row w) := by
  have m := bounds w
  have e := Nat.pow_le_pow_right (by decide : 0<2) (show w.length+1≤6 by omega)
  have q := verify ⟨number w-1,by omega⟩
  dsimp only at q
  rw [Nat.sub_add_cancel m.1,inverse _ _ l] at q
  exact ⟨q.1,sound q.2⟩

end Rule30.Quick.Stop.Free.Port.Cadence
