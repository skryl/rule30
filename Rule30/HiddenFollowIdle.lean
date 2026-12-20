import Rule30.HiddenFollowSwitch

/-!
Without a request the storage record and the entire half-line to its
east return every 17 ticks in the rightward frame. One can still
recover all three independent bits after arbitrarily many returns.
-/
namespace Rule30.HiddenFollow
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {n : Nat} {a b c : Bool}

theorem background (n : Nat) (a b c : Bool) (i : Int) (l : origin n+81≤i) :
    input n false a b c i=lane false 0 (i-(origin n+81)) := by
  by_cases g : origin n+159≤i
  · rw [input,east _ _ _ g,lane]
    simp only [Station.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    change (tile false).testBit _=(tile false).testBit _
    congr 1
    omega
  rw [high n false a b c false false false false i l]
  have z : ∀ j : Fin 78, (bits false false false false).testBit (81+j.val)=
      lane false 0 j.val := by decide +kernel
  have k := z ⟨(i-(origin n+81)).toNat,by omega⟩
  dsimp only at k
  rw [show i=origin n+↑(81+(i-(origin n+81)).toNat:Nat) by omega,
      (installed n false false false false).1 _ (by omega),k]
  congr 1
  omega

theorem guard (n : Nat) (a b c : Bool) (t : Nat) (i : Int) (l : origin n+81≤i) :
    frame (input n false a b c) t i=lane false t (i-(origin n+81)) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,background _ _ _ _ _ l]
  | succ t ih =>
    rw [advance,ih _ (by omega),ih _ (by omega),ih _ (by omega),lane_next,
      show i+1-(origin n+81)=i-(origin n+81)+1 by omega,
      show i+2-(origin n+81)=i-(origin n+81)+2 by omega]

theorem once (n : Nat) (a b c : Bool) (i : Int) (l : origin n≤i) :
    frame (input n false a b c) 17 i=input n false a b c i := by
  by_cases e : origin n+81≤i
  · rw [guard _ _ _ _ _ _ e,background _ _ _ _ _ e]
    rfl
  have z : ∀ a b c, play (bits false a b c) 17 % 2^81 =
      bits false a b c % 2^81 := by decide +kernel
  have h := (installed n false a b c).1
  rw [show i=origin n+↑(i-origin n).toNat by omega,
    ((evolve h 17).trim (m:=81) (by decide) (z a b c)) _ (by omega),
    (Strip.trim h (m:=81) (by decide) rfl) _ (by omega)]

theorem returns (n : Nat) (a b c : Bool) (k : Nat) (i : Int) (l : origin n≤i) :
    frame (input n false a b c) (17*k) i=input n false a b c i := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add,Ruler.same (once n a b c) _ _ l,ih]

theorem preserved (n : Nat) (a b c : Bool) (k : Nat) :
    Record (frame (input n false a b c) (17*k)) (origin n) false a b c := by
  intro i h
  rw [returns _ _ _ _ _ _ (by omega)]
  exact (installed n false a b c).1 _ h

end Rule30.HiddenFollow
