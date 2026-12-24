import Rule30.CouplerStripeDuplexContact

/-! One raw moving tap suffices to identify all three commands. Two
bits following the first high are read at offsets one and three.
No end address, count or timing from the source is used. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word short)

def select (a b : Bool) : Bits :=
  if a then (true,false) else if b then (false,true) else (true,true)

def read (x : Row) (t : Nat) := select (signal x (t+1)) (signal x (t+3))

private def tailRow (s : Bits) (u : Nat) : Row := fun j =>
  if j≤startAt s+2 then front s (j-(startAt s-1)) else u.testBit (j-7).toNat

private theorem table : ∀a b : Bool,∀u : Fin 16,(a,b)≠(false,false) →
    select (run (tailRow (a,b) u.val) 3 3) (run (tailRow (a,b) u.val) 5 5)=(a,b) :=
  by decide +kernel

theorem Fuel.last {x : Row} {i : Nat} {s : Bits} (h : Fuel x i 1 s) (a : Active s) :
    let d : Int := 2*↑i+4
    select (run x 3 (d+3)) (run x 5 (d+5))=s := by
  let d : Int := 2*↑i+4
  let u : Fin 16 := ⟨word x (d+7) 4,short ..⟩
  have l (j : Int) (p : 0≤j) (q : j≤10) :
      x (d+j)=tailRow s u.val j := by
    by_cases e : j≤startAt s+2
    · rw [tailRow,if_pos e,h.body _ (by dsimp [d];omega) (by dsimp [d,point];omega),
        show d+j-point i 1 s=j-(startAt s-1) by dsimp [d,point];omega]
    have z : 4≤startAt s := by unfold startAt;split <;> omega
    rw [tailRow,if_neg e]
    change x (d+j)=(word x (d+7) 4).testBit (j-7).toNat
    rw [Center.word_bit _ _ (by omega),show d+7+↑(j-7).toNat=d+j by omega]
  change select (run x 3 (d+3)) (run x 5 (d+5))=s
  rw [shifted l 3 3 (by omega) (by omega),shifted l 5 5 (by omega) (by omega)]
  exact table s.1 s.2 u a

theorem decode {x : Row} {n : Nat} {s : Bits} (h : Fuel (run x 6) 6 (3*n) s)
    (l : 0<n) (a : Active s) : read x (date n)=s := by
  let k := 3*n-1
  have b := h.later (show k≤3*n by unfold k;omega)
  rw [show 3*n-k=1 by unfold k;omega] at b
  have p := b.last a
  dsimp only at p
  simp only [←run_add] at p
  rw [read,signal,signal]
  rw [show 6+2*k+3=date n+1 by unfold k date;omega,
    show 6+2*k+5=date n+3 by unfold k date;omega,
    show (2:Int)*↑(6+k:Nat)+4+3=↑(date n+1:Nat)+10 by unfold k date;omega,
    show (2:Int)*↑(6+k:Nat)+4+5=↑(date n+3:Nat)+10 by unfold k date;omega] at p
  exact p

end Rule30.WriteChain.Duplex
