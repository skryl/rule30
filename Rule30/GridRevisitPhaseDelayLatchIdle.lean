import Rule30.GridRevisitPhaseDelayLatchSignal

/-! Both answers are absent from the entire idle field. -/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
open HiddenFollow.Phase
open HiddenTile (Strip)
open Plan.Packed (ones ones_bit)

def field (p : Nat) := 2^1194*body true p+body true (p+13)
def spots (q : Nat) (d : Bool) : Nat → Nat
  | 0 => ones 2372
  | k+1 => spots q d k &&&
      (if (flag d).testBit k then q >>> k else (q >>> k) ^^^ ones 2372)

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2600
set_option Elab.async false

private theorem cells : ∀p : Fin 34, ∀d, spots (field p.val) d 17=0 := by decide +kernel

theorem excluded (d : Bool) (p : Nat) : spots (field p) d 17=0 := by
  have h := cells ⟨p%34,by omega⟩ d
  simp only [field,body,Nat.mod_mod,show (p%34+13)%34=(p+13)%34 by omega] at h ⊢
  exact h

private theorem track {q i k : Nat} {d : Bool} (l : i<2372)
    (e : ∀u,u<k → q.testBit (i+u)=(flag d).testBit u) :
    (spots q d k).testBit i=true := by
  induction k with
  | zero => rw [spots,ones_bit,decide_eq_true l]
  | succ k ih =>
    rw [spots,Nat.testBit_and,ih (fun u a => e u (by omega)),Bool.true_and]
    split <;> rename_i w
    · rw [Nat.testBit_shiftRight,Nat.add_comm k i,e k (by omega),w]
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm k i,e k (by omega),ones_bit,
      decide_eq_true l,Bool.eq_false_iff.mpr w]
    rfl

theorem dark {x : Row} {i j : Int} {p : Nat} (h : Tap.Supply x j p)
    (l : i+16<j) (d : Bool) : ¬Mark x i d := by
  let n := (j-17-i).toNat/1194
  let a := j-1194*↑n
  let z := (i-(a-2388)).toNat
  have u : z<2372 := by unfold z a n;omega
  have b := Wheel.Hold.skip h n
  have g : Strip x (a-2388) 2388 (field (p+13*n)) := by
    rw [show a-2388=a-↑(span true)-↑(span true) by rw [show span true=1194 by rfl];omega]
    exact HiddenTile.Pace.join b.tail.head b.head (parts _ _).1
  intro y
  have w := track (d:=d) (q:=field (p+13*n)) (k:=17) u (by
    intro r v
    rw [←g (z+r) (by omega),show a-2388+↑(z+r:Nat)=i+↑r by unfold z a n;omega,y _ v])
  rw [excluded,Nat.zero_testBit] at w
  contradiction

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
