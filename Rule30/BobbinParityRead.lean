import Rule30.BobbinParityOrbit

/-! Uniqueness in every block of consecutive readings. The east controls can then be read from the tap word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

variable (c : Clock)

theorem distinct (q : Nat) (l : m<2^k) (r : n<2^k)
    (e : word c q m k=word c q n k) : m=n := by
  induction k generalizing m n with
  | zero => simp at l r;omega
  | succ k ih =>
    rw [Nat.pow_succ] at l r
    have z (a b : Nat) :
        word c q a (k+1)=word c q b (k+1) →
        word c q a k=word c q b k ∧ digit c q a k=digit c q b k := by
      rw [snoc,snoc]
      intro h
      exact (List.append_inj h (by rw [length,length])) |>.imp_right (fun g => by simpa using g)
    obtain ⟨u,v⟩ := z _ _ e
    by_cases a : m<2^k
    · by_cases b : n<2^k
      · exact ih a b u
      obtain ⟨j,s⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
      rw [Nat.add_comm] at s
      rw [s,stable] at u
      rw [s,toggle,ih a (by omega) u] at v
      simp at v
    obtain ⟨i,s⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    rw [Nat.add_comm] at s
    rw [s,stable] at u
    by_cases b : n<2^k
    · rw [s,toggle,ih (by omega) b u] at v
      simp at v
    obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    rw [Nat.add_comm] at g
    rw [g,stable] at u
    rw [s,g,ih (by omega) (by omega) u]

theorem selected (q : Nat) (l : m<2^k) :
    seek c q (word c q m k) k=m := by
  apply distinct c q (search _ _ _ _).1 l
  have h := found c q (word c q m k)
  rwa [length] at h

def control (q m k : Nat) :=
  state c q m (c.tap k+1) || state c q m (c.tap k+2)
def change (q m k : Nat) := digit c q m k ^^ digit c q (m+1) k
def gate (q k : Nat) (w : Word) := control c q (seek c q w k) k
def update (q k : Nat) (w : Word) := change c q (seek c q w k) k

theorem step (q m k : Nat) :
    digit c (q+1) m k=(digit c q m k ^^ control c q m k) := by
  unfold digit control state
  rw [show date c (q+1) m=date c q m+1 by unfold date;omega,HiddenTile.advance]
  rfl

theorem read (q k : Nat) (h : m<2^k) :
    gate c q k (word c q m k)=control c q m k ∧
    update c q k (word c q m k)=change c q m k := by
  rw [gate,update,selected c q h];exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
