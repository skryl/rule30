import Rule30.QueueDialGongResult

/-! Seek the first difference going west, or test an inclusive interval whose left endpoint has already been found. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
def agrees (cap i : Int) (x y : Row) := ∀a,i≤a → a≤cap → x a=y a

def seek (cap : Int) (x y : Row) (i : Int) :=
  i≤cap ∧ x i≠y i ∧ ∀a,i<a → a≤cap → x a=y a

def first (cap i : Int) (x y : Row) (d : Nat) :=
  0<d ∧ agrees cap i (frame x d) y ∧ ∀s,0<s → s<d → ¬agrees cap i (frame x s) y

def beats (cap i : Int) (x y : Row) : Nat → Nat → Prop
  | 0,t => t=0
  | k+1,t => ∃u d,first cap i x y u ∧ beats cap i (frame x u) y k d ∧ t=u+d

variable (q : Clock)

theorem found {x y : Row} (j : Nat) (h : Rightmost x y (q.tap j)) (a : Int) :
    seek q.d x y a ↔ a=q.tap j := by
  have m : q.tap j≤q.d := by unfold Clock.tap;omega
  constructor
  · rintro ⟨l,g,f⟩
    rcases Int.lt_trichotomy a (q.tap j) with u|u|u
    · exact False.elim (h.1 (f _ u m))
    · exact u
    exact False.elim (g (h.2 _ u))
  rintro rfl
  exact ⟨m,h.1,fun a l _ => h.2 a l⟩

theorem detect (j m n : Nat) :
    Rightmost (q.row (n+2^j*(2*m+1))) (q.row n) (q.tap j) := by
  refine ⟨?_,q.periodic n j _⟩
  rw [q.stride,decide_eq_true (by omega)]
  simp

theorem exactBand (a t j : Nat) :
    agrees q.d (q.tap j) (q.row (a+t)) (q.row a) ↔ 2^(j+1)∣t := by
  constructor
  · intro h
    have u : q.matchesAt (q.row (a+t)) (q.row a) j=true :=
      (q.band ..).mpr fun b l => h b (by omega)
    obtain ⟨k,rfl⟩ := (q.period ..).mp u
    have e := h (q.tap j) (by omega) (by unfold Clock.tap;omega)
    rw [q.stride] at e
    have g : k%2≠1 := by
      intro p
      rw [decide_eq_true p] at e
      simp at e
    refine ⟨k/2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*(k/2)=k by omega]
  rintro ⟨k,rfl⟩ i l _
  exact q.periodic _ _ k i (Int.lt_of_lt_of_le (q.decrease j) l)

theorem inclusive (a b j : Nat) :
    agrees q.d (q.tap j) (q.row a) (q.row b) ↔
    q.matchesAt (q.row a) (q.row b) (j+1)=true := by
  rcases Nat.le_total a b with z|z
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le z
    have u : agrees q.d (q.tap j) (q.row a) (q.row (a+t)) ↔
        agrees q.d (q.tap j) (q.row (a+t)) (q.row a) :=
      forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => eq_comm
    rw [u,exactBand,←q.period a t (j+1),q.residue,q.residue,eq_comm]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le z
  rw [exactBand,q.period]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
