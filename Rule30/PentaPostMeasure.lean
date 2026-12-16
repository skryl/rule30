import Rule30.PentaPostPulse

/-! A fixed looping CM2 program gives arbitrarily long genuine
five-phase inputs. The second counter is unconstrained. -/
namespace Rule30.Penta.Post.Rhythm
set_option Elab.async false
open DoubleRelay.Bobbin.Universal (number pack program initial)
open Twin (Timing capacity fits warmup install)

theorem register {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    s.y<number p s := by
  have base : s.y<13^s.y :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  rw [number,pack]
  apply Nat.lt_of_lt_of_le base
  have positive (m k : Nat) (h : 0<m) : 0<m^k := Nat.pow_pos h
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (positive _ _ (by decide)) (positive _ _ (by decide))))
    (Nat.le_mul_of_pos_right _ (positive _ _ (by decide))))
    (Nat.le_mul_of_pos_right _ (positive _ _ (by decide))))
    (Nat.le_mul_of_pos_right _ (positive _ _ (by decide)))

theorem delay {Q : Type} [DecidableEq Q] {p : Counter.Program Q}
    (d : Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) :
    s.x<(Twin.install d s).length := by
  have k : 0<d.A-10*d.F := by have := d.positive;omega
  have h := Twin.fits s.x s.y
  have pos := Nat.two_pow_pos s.y
  have z : s.x<2^s.x := Nat.lt_two_pow_self
  have v : s.x<warmup d (s.x+s.y+1) :=
    Nat.lt_of_lt_of_le (show s.x<capacity (s.x+s.y+1)-1 by omega)
      (Nat.le_mul_of_pos_left _ k)
  rw [Twin.install,Twin.scheduled,Twin.delay,List.length_append,List.length_replicate]
  exact Nat.lt_of_lt_of_le v (Nat.le_add_right _ _)

theorem extent (p : Two.CM.Table) (s : Two.CM.State) :
    s.y<(Pulse.input p s).length := by
  have v := register (Two.CM.program p) (Two.CM.start p s)
  exact Nat.lt_trans v (delay Pulse.timing Pulse.wide
    (initial (Two.CM.program p) (Two.CM.start p s)))

def control (y : Nat) : Two.CM.State := ⟨0,0,y⟩
def tape (y : Nat) := Pulse.input Two.CM.example3 (control y)
def width (y : Nat) := (tape y).length
def row (y : Nat) := Post.row Two.CM.example3 (control y)

theorem large (y : Nat) : y<width y := extent _ (control y)

theorem live (y : Nat) : ¬Two.CM.Terminates Two.CM.example3 (control y) :=
  fun h => Nat.lt_irrefl 0 ((Two.CM.example3_result _ _).mp h)

theorem no_mark (y t : Nat) : alarm (trace (row y)) t=false :=
  silent _ _ (live y) t

end Rule30.Penta.Post.Rhythm
