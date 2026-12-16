import Rule30.CopperGuardFarRange
/-! A single snapshot suffices for the first low, with
four cells of western context for the farthest possible gate. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

variable {x : Row} {s a b i : Int} {t : Nat}

def expected (j : Int) := if j<0 then bit (2+j) else Nat.testBit 6 j.toNat

def Candidate (x : Row) (s b : Int) :=
  ∀j, s-4≤j → j≤b+3 → x j=expected (j-b)

def Pin (x : Row) (s b : Int) :=
  ∀j, s-4≤j → j≤b+1 → x j=expected (j-b)

def Match (x : Row) (s i : Int) :=
  ∃b, s≤b ∧ b+3≤i ∧ Candidate x s b

theorem genuine (h : Ready x a) (l : x (a+3)=false) :
    Candidate x s a := by
  have p := h.2.2 (h.2.1.mpr l)
  intro j _ e
  by_cases q : j<a
  · rw [expected,if_pos (by omega),h.1.1 _ q]
  have g := word_bit x a (show (j-a).toNat<6 by omega)
  have r : ∀d : Fin 4, Nat.testBit 54 d.val=Nat.testBit 6 d.val := by decide +kernel
  rw [p,show a+↑(j-a).toNat=j by omega] at g
  rw [expected,if_neg (by omega),←g]
  exact r ⟨(j-a).toNat,by omega⟩

private theorem missing : ∀p : Fin 143, ¬∀j : Fin 6,
    bit (↑p.val+↑j.val)=expected (↑j.val-4) := by decide +kernel

theorem west (h : Base x a (2+39*↑t)) (l : s≤b) (e : b+1<a) :
    ¬Pin x s b := by
  intro f
  let v := 2+39*↑t+(b-4-a)
  let p : Fin 143 := ⟨(v%143).toNat,by omega⟩
  have eq : (p.val:Int)=v%143 := by unfold p;simp;omega
  apply missing p
  intro j
  have r := f (b-4+↑j.val) (by omega) (by omega)
  rw [h _ (by omega),show b-4+↑j.val-b=↑j.val-4 by omega] at r
  rw [←r]
  exact same (by unfold v at eq;omega)

end Rule30.Copper.GuardSharp
