import Rule30.WatchHeadCanalLaneOpening

/-! Identify both ends of the long calculation. The western
output is determined by the Canal wall. The eastern input is
the 21-bit sender word followed by the Lane carrier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
open Packet

set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem reduce {a w p : Nat} (l : 0<p)
    (e : (a >>> p)%2^(w-p)=a%2^(w-p)) (i : Nat) (h : i<w) :
    a.testBit i=a.testBit (i%p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<p
    · rw [Nat.mod_eq_of_lt k]
    have q := congrArg (fun x => Nat.testBit x (i-p)) e
    dsimp only at q
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : i-p<w-p),Bool.true_and,Bool.true_and,
      Nat.testBit_shiftRight,show p+(i-p)=i by omega] at q
    exact q.trans ((ih _ (by omega : i-p<i) (by omega)).trans
      (congrArg _ (Nat.mod_eq_sub_mod (by omega : p≤i)).symm))

private def eastern := initial >>> 127641

private theorem repeats :
    (eastern >>> 36)%2^(127599-36)=eastern%2^(127599-36) ∧
    (target >>> 533)%2^(127608-533)=target%2^(127608-533) := by decide +kernel

private theorem bases :
    (∀ i : Fin 21, initial.testBit (127620+i.val)=seed.testBit i.val) ∧
    (∀ i : Fin 36, eastern.testBit i.val=rail 0 (21+i.val)) ∧
    (∀ i : Fin 533, target.testBit i.val=ground 0 ((127607-i.val)%533)) ∧
    (∀ i : Fin 12, target.testBit (127608+i.val)=(0x800:Nat).testBit i.val) := by
  decide +kernel

theorem inputAt (i : Nat) (l : i<127620) :
    initial.testBit (127620+i)=body 0 seed i := by
  rw [body]
  split
  · rename_i h
    exact bases.1 ⟨i,h⟩
  have e : initial.testBit (127620+i)=eastern.testBit (i-21) := by
    rw [eastern,Nat.testBit_shiftRight,show 127641+(i-21)=127620+i by omega]
  rw [e,reduce (by decide) repeats.1 _ (by omega),bases.2.1 ⟨(i-21)%36,by omega⟩]
  exact railEq rfl (by dsimp;omega)

theorem outputAt (i : Nat) (l : i<127608) :
    target.testBit i=ground 0 (127607-i) := by
  rw [reduce (by decide) repeats.2 _ l,bases.2.2.1 ⟨i%533,by omega⟩]
  dsimp only
  rw [show (127607-i%533)%533=(127607-i)%533 by omega,Canal.period]

def floorAt (n : Nat) := root 0 n-127620
def topAt (n : Nat) := station 0 n-127607

theorem endAt (n : Nat) : floorAt n+↑(63810:Nat)=topAt n := by
  have h : T 0=63810 := rfl
  unfold floorAt topAt root
  omega

theorem aligns (n : Nat) :
    Has (run (board 0 n true) 63810) (topAt n) 127620 target := by
  intro i l
  have h := landing 0 n true
  by_cases w : i<127608
  · rw [outputAt _ w,show topAt n+↑i=station 0 n-↑(127607-i:Nat) by unfold topAt;omega]
    exact (h.1 _).symm
  have p := bases.2.2.2 ⟨i-127608,by omega⟩
  dsimp only at p
  rw [show 127608+(i-127608)=i by omega] at p
  rw [p,show topAt n+↑i=station 0 n+1+↑(i-127608:Nat) by unfold topAt;omega]
  exact h.2.1 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
