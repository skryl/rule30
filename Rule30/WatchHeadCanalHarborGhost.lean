import Rule30.WatchHeadCanalHarborLive

/-! A live Y suffix reproduces the complete right-hand movie
of the exhausted input after any odd number of half periods.
The left steering field lies outside this moving projection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem single : board (some true)=Flare.Copy.flip (board none) 42 := by
  funext i
  rw [board,board,put,Flare.Copy.flip,put]
  by_cases h : i=42
  · subst i;decide
  rw [if_neg h,show fuel (some true)=fuel none ^^^ 1 by decide,Nat.testBit_xor]
  split
  · rfl
  split
  · rfl
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤(i-42).toNat)
    Nat.lt_two_pow_self),Bool.xor_false]

theorem early :
    run (board (some true)) 512 554=false ∧
    run (board (some true)) 512 556=false := by
  rw [show (556:Int)=42+↑(2:Nat)+↑(512:Nat) by decide,
    show (554:Int)=42+↑(0:Nat)+↑(512:Nat) by decide,sample,sample]
  decide +kernel

private theorem advance (v w : Option Bool)
    (h : Ray.walk (fuel v) 8192=fuel w) :
    ∀i≥42, frame (board v) 8192 i=board w i := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=42+↑j := ⟨(i-42).toNat,by omega⟩
  exact (((test v).upper.run 8192 j).trans
    (congrArg (·.testBit j) h)).trans ((test w).upper j).symm

theorem shifted (n : Nat) :
    ∀i≥42,frame (board (some true)) (8192*(2*n+1)) i=board none i := by
  have p := advance (some true) none (by decide +kernel)
  have q := advance none (some true) (by decide +kernel)
  induction n with
  | zero => exact p
  | succ n ih =>
    intro i hi
    rw [show 8192*(2*(n+1)+1)=8192*(2*n+1)+8192+8192 by omega,Ruler.add,Ruler.add]
    have a (j : Int) (g : j≥42) :=
      (Ruler.same ih 8192 j g).trans (q j g)
    exact (Ruler.same a 8192 i hi).trans (p i hi)

theorem samePhase (n t : Nat) :
    let lag := 8192*(2*n+1)
    (lag+t)%(2*n+1)=t%(2*n+1) ∧
    (∀i≥42,frame (board (some true)) (lag+t) i=frame (board none) t i) ∧
    ¬(reply true).fires (run (board (some true)) (lag+t)) := by
  dsimp only
  refine ⟨by rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod],?_,?_⟩
  · rw [Ruler.add]
    exact Ruler.same (shifted n) t
  rw [plain]
  simp

theorem opposite :
    (reply true).fires (run (board none) 3380) ∧
    ∀t,¬(reply true).fires (run (board (some true)) t) := by
  simp [plain]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
