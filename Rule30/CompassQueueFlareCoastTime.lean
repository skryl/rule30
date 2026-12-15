import Rule30.CompassQueueFlareCoastCone

/-! Every pair of diagonal Flare traces has a matching bit
in the first sixteen ticks. A short modular table separates
the sixteen-bit words from all their complements. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Ruler (frame)
open Fast (Clock)

private def sample (b : Bool) (p : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sample b p t+2^t*(b ^^ bit (↑p+40*↑t)).toNat

private def table : Nat := 0x80800000402004000000064500200a40038400400022040042041810080300044000310040c14016006000801000000241000001008c0000420100042100460022000800004a0203040001408042002458100000428861c000000100000000003042050000001200008002810980800000401014020000900008040120005002c010180800

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem classify : ∀ i : Fin 143,∀ b : Bool,
    table.testBit (sample b i.val 16%1071)=b := by decide +kernel

theorem noComplement (p q : Int) :
    ¬∀ k : Nat,k<16 → bit (p+40*↑k)≠bit (q+40*↑k) := by
  intro a
  let i : Fin 143 := ⟨(p%143).toNat,by omega⟩
  let j : Fin 143 := ⟨(q%143).toNat,by omega⟩
  have h (n : Nat) (l : n≤16) : sample false i.val n=sample true j.val n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sample,sample,ih (by omega),
        same (i:=↑i.val+40*↑n) (j:=p+40*↑n) (by dsimp [i];omega),
        same (i:=↑j.val+40*↑n) (j:=q+40*↑n) (by dsimp [j];omega),
        Bool.false_xor,Bool.true_xor,Bool.eq_not_of_ne (a n l)]
  have u := classify i false
  rw [h 16 (by decide),classify j true] at u
  contradiction

theorem delay {x : Row} {r p : Int} {A B d H : Nat}
    (a : Pair x r p A B)
    (f : ∀ t,frame x (t+H) (r-1+↑d)≠frame x t (r-1+↑d)) :
    B<A+51*d+H+15 := by
  by_cases l : B<A+51*d+H+15
  · exact l
  exfalso
  apply noComplement (p-1+↑d+40*(↑(A+28*d:Nat)+↑H)) (p-1+↑d+40*↑(A+28*d:Nat))
  intro k e
  have u := f (A+28*d+k)
  rw [a.cone d _ (by omega) (by omega),a.cone d _ (by omega) (by omega)] at u
  rw [show p-1+↑d+40*(↑(A+28*d:Nat)+↑H)+40*↑k=
      p-1+↑d+40*↑(A+28*d+k+H:Nat) by omega,
    show p-1+↑d+40*↑(A+28*d:Nat)+40*↑k=p-1+↑d+40*↑(A+28*d+k:Nat) by omega]
  exact u

theorem tap (c : Clock) (j : Nat) {r p : Int} {A B d : Nat}
    (a : Pair c.x r p A B) (l : c.tap j=r-1+↑d) :
    B<A+51*d+c.P*2^j+15 := by
  apply delay a
  intro t
  rw [Nat.add_comm,Ruler.add,←l]
  exact (Ruler.front (c.change j) t).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
