import Rule30.QueueDialKiteRank

/-! At each flash, retain one bit on the east-moving ray. The
westward comparison launched two sites later meets that ray one
tick later. This reconstructs the lower ranks without a tap table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

def past (x : Row) : Nat → Nat → Bool
  | 0,_ => false
  | s+1,m => if m<2 then false else past x s (m-2) || flash x s (m-2)

theorem crossing (s m : Nat) :
    (m+2)/2=m/2+1 ∧ (m+2)%2=m%2 ∧
    2*↑(s+1:Nat)-↑((m+2)/2:Nat)-↑((m+2)%2:Nat)=
      2*(s:Int)-↑(m/2:Nat)-↑(m%2:Nat)+1 := by omega

variable (w : Word)

theorem positions (s m : Nat) (g : past (line w) s m=true) :
    ∃i,m=lead w s+depth i := by
  induction s generalizing m with
  | zero => simp [past] at g
  | succ s ih =>
    rw [past] at g
    split at g
    · contradiction
    next h =>
      obtain ⟨i,e⟩ : ∃i,m-2=lead w s+depth i := by
        rcases Bool.or_eq_true_iff.mp g with f|f
        · exact ih _ f
        exact station w _ _ f
      exact ⟨i,by unfold lead at *;omega⟩

theorem keep (u z : Nat) (g : flash (line w) u (lead w u+z)=true) (s : Nat) (l : u<s) :
    past (line w) s (lead w s+z)=true := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [past,if_neg (by unfold lead;omega),
      show lead w (s+1)+z-2=lead w s+z by unfold lead;omega,Bool.or_eq_true]
    by_cases h : u=s
    · subst s;exact .inr g
    exact .inl (ih (by omega))

theorem lit (s k d : Nat) (g : age w s=2^k*(2*d+1))
    (i : Nat) (h : i<k) (l : 2^i≤s) :
    past (line w) s (lead w s+depth i)=true := by
  have a : 2^(i+1)∣age w s := by rw [g];exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
  have p : 0<age w s := by rw [g];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨j,f⟩ := a
  cases j with
  | zero => rw [Nat.mul_zero] at f;omega
  | succ j =>
    have y : age w (s-2^i)=2^i*(2*j+1) := by
      have b : age w s=2^i*(2*j+1)+2^i := by
        rw [f,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
        congr 1
      unfold age at *;omega
    have a := Nat.two_pow_pos i
    exact keep w (s-2^i) (depth i) ((emits w _ _ _ y _).mpr rfl) s (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
