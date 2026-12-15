import Rule30.WatchHeadRearmCut
import Rule30.WatchEncoding

/-! A constant-size western insert for the always-active receiver,
or an optional finite insert for exactly n enabled rounds. The rest
of the eastern input is included literally. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Watched.Control (build left right wall wall_read ground Code)

def mode : Option Nat → Modes
  | none => always
  | some n => untilRound n

def width : Option Nat → Nat
  | none => 1524
  | some n => 310*n

def packed (z : Nat) := 164+2^9*z
def install (d : Option Nat) (z : Nat) := build (west (mode d) 0) (packed z)

theorem tail (d : Option Nat) (z i : Nat) : install d z (-↑(i+width d))=ground 0 i := by
  rw [install,left]
  cases d with
  | none => exact exterior 0 i
  | some n => exact cutoff_exterior n i

theorem installed (d : Option Nat) (z : Nat) : Armed (install d z) (mode d) := by
  refine ⟨left _ _,?_⟩
  intro i hi
  rw [install,right,packed,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 164<2^9),if_pos hi]

theorem suffix (d : Option Nat) (z i : Nat) :
    install d z (10+↑i)=z.testBit i := by
  rw [install,show (10:Int)+↑i=1+↑(9+i:Nat) by omega,right,packed,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 164<2^9),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem stopped (n z : Nat) :
    detector.eventually (install (some n) z) ↔ ∃ j<n, sample (install none z) j=true := by
  apply cutoff (installed _ _) (installed _ _)
  intro i hi
  rw [install,install,build,build,if_neg (by omega),if_neg (by omega)]

def base (d : Option Nat) : Int := 1-↑(width d)

def patch (d : Option Nat) (z : Nat) :=
  List.ofFn fun i : Fin (width d+(packed z).log2+1) => install d z (base d+↑i.val)

def code (d : Code (Option Nat)) (z : Code Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := base (d w)
  data w := patch (d w) (z w)

theorem placed (d : Code (Option Nat)) (z : Code Nat) (w : List Bool) :
    (code d z).row w=install (d w) (z w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases lt : i<base (d w)
  · rw [if_pos lt,wall_read]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑(j+width (d w)) := by
      unfold base at lt
      exact ⟨(-i).toNat-width (d w),by omega⟩
    rw [tail,show (base (d w)- -↑(j+width (d w))-1).toNat=j by unfold base;omega]
  rw [if_neg lt]
  by_cases b : (i-base (d w)).toNat<(patch (d w) (z w)).length
  · rw [dif_pos b]
    simp only [patch,List.get_eq_getElem,List.getElem_ofFn,
      show base (d w)+↑(i-base (d w)).toNat=i by omega]
  rw [dif_neg b]
  simp only [patch,List.length_ofFn,base] at b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [install,right,Watched.short _ _ (by omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
