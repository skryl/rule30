import Rule30.QuickLibrarySteerPicketWaveTrace

namespace Rule30.Quick.Seven.Library.Steer.Picket.Wave
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The two command bits are at sites 96 and 97. The entire
right continuation from site 704 is unrestricted. -/

def key (a b : Bool) := 0x211f492b8df0 + 4*a.toNat + 8*b.toNat
def west := 0x2fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf
def data (a b : Bool) := join 1 750 west (key a b)
def seed (a b : Bool) (y : Row) : Row := fun i =>
  if i<94 then stock i else if i<704 then (key a b).testBit (i-94).toNat else y i

structure Board (x : Row) (a b : Bool) : Prop where
  pre : Prefix x 94
  keys : Has x 94 610 (key a b)

def atStation (x : Row) (j : Nat) : Row := fun i => x (i+7*j)

variable {x : Row} {a b : Bool} {m n j w p z : Nat}

theorem loaded (a b : Bool) (y : Row) : Board (seed a b y) a b := by
  refine ⟨fun i l => by rw [seed,if_pos l],?_⟩
  intro i l
  rw [seed,if_neg (by omega),if_pos (by omega),show ((94:Int)+i-94).toNat=i by omega]

theorem Board.command (h : Board x a b) : x 96=a ∧ x 97=b := by
  have q : (key a b).testBit 2=a ∧ (key a b).testBit 3=b := by
    cases a <;> cases b <;> decide
  exact ⟨(h.keys 2 (by decide)).symm.trans q.1,(h.keys 3 (by decide)).symm.trans q.2⟩

theorem Board.packed (h : Board x a b) : Has x (-656) 1360 (data a b) := by
  have d : Has x (-656) 750 west := h.pre.read (by decide) (by decide +kernel)
  exact d.append h.keys

theorem Board.initial (h : Board x a b) (l : j≤13) : Prefix x (7*j+2) :=
  fun i e => h.pre i (by omega)

theorem placed (h : Prefix x (7*j+2)) : Head (atStation x j) := by
  intro i l
  exact (h (i+7*j) (by omega)).trans (space 0 _ _ (by omega))

theorem unplace (h : Head (atStation x j)) : Prefix x (7*j+2) := by
  intro i l
  have a := h (i-7*j) (by omega)
  rw [atStation,Int.sub_add_cancel] at a
  exact a.trans (space 0 _ _ (by omega))

theorem align (x : Row) (j n : Nat) :
    run (atStation x j) n = atStation (run x n) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih]
    funext i
    simp only [atStation,Rule30.step]
    rw [show i-1+7*(j:Int)=i+7*j-1 by omega,show i+1+7*(j:Int)=i+7*j+1 by omega]

theorem protect (h : Prefix x (7*j+2)) (s : silent (atStation x j)) : silent x := by
  intro n
  by_cases u : j=0
  · subst j
    have a := s n
    rw [align,atStation] at a
    exact a
  have e := (placed h).returns (n:=n) (fun k _ => s k)
  rw [align] at e
  exact unplace e 2 (by omega)

theorem shifted {i : Int} (h : Has x i m z) (q : 2-(p:Int)+7*j=i) :
    Has (atStation x j) (2-(p:Int)) m z := by
  intro k l
  rw [atStation,h _ l]
  congr 1;omega

end Rule30.Quick.Seven.Library.Steer.Picket.Wave
