import Rule30.PortWriteGate

/-!
A single orbit under a repeating two-card controller. Its fixed
nine-cell interface has three literal inputs at the first visit.
At each later visit the same rule applies to three actual sites.
-/
namespace Rule30.PortWrite.Gate
open Carrier
open Plan.Packed (pack pack_bit pack_lt)

def program : Script := fun k => if k%2=0 then first else second
def record (v : Bits) (k : Nat) := memory program v (2*k)
def row (v : Bits) := start program v
def station (v : Bits) (k : Nat) := move (row v) (14*k) (2*k)

theorem cyclic : Cyclic program 0 2 := by
  intro k _
  unfold program
  rw [show (k+2)%2=k%2 by omega]

theorem dates (k : Nat) : date program k=7*k ∧ reach program k=k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [date,reach,ih.1,ih.2,Nat.mul_succ]
    unfold program
    split <;> exact ⟨rfl,rfl⟩

theorem stage (v : Bits) (k : Nat) :
    Agree 0 (station v k) (tape program 0) ∧ read (station v k)=record v k := by
  have e : tape program (2*k)=tape program 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ]
      have h : Cyclic program (2*k) 2 := fun j _ => cyclic j (by omega)
      rw [h.loop,ih]
  have a := orbit program v (2*k)
  rw [(dates _).1,(dates _).2,←Nat.mul_assoc,e] at a
  exact a


theorem advance (v : Bits) (k : Nat) : record v (k+1)=next (record v k) := by
  rw [record,Nat.mul_succ,memory,memory,
    show program (2*k+1)=second by rw [program,if_neg (by omega)],
    show program (2*k)=first by rw [program,if_pos (by omega)]]
  rfl

variable {v : Bits}

theorem Ready.running (h : Ready v) (k : Nat) : Ready (record v k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [advance];exact ih.restored

theorem Ready.logic (h : Ready v) (k : Nat) :
    record v (k+1) 0=operation (record v k 0) (record v k 6) (record v k 8) := by
  rw [advance]
  exact (h.running k).command.2

theorem at_site (v : Bits) (k j : Nat) :
    run (row v) (14*k) (1-↑(2*k:Nat)+j)=record v k j := by
  rw [← (stage v k).2,read,station,move]
  congr 1
  omega

theorem Ready.physical (h : Ready v) (k : Nat) :
    let y := run (row v) (14*k)
    let u : Int := 1-↑(2*k:Nat)
    run (row v) (14*k+14) (u-2)=operation (y u) (y (u+6)) (y (u+8)) := by
  dsimp only
  have q := h.logic k
  rw [←at_site,←at_site,←at_site,←at_site] at q
  rw [Nat.mul_succ 14,show (1:Int)-↑(2*(k+1):Nat)+↑(0:Nat) = 1-↑(2*k:Nat)-2 by omega,
      Int.natCast_zero,Int.add_zero] at q
  exact q

end Rule30.PortWrite.Gate
