import Rule30.WatchHeadShadowPair

/-! The high visit's changed cell determines whether the next
low visit toggles a second record. The transmission has a fixed XOR
mask for each parity. All lower cells can be changed arbitrarily
after the first write without affecting this dependency. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

def toggled (x : Row) (r : Int) := frame x 1 (r-2) ^^ x (r-2)

namespace Spot

variable {e : Receiver} {i : Nat} (s : Spot e i)

def row (m : Nat) := frame e.seed (s.date m)

def mask (m : Nat) :=
  frame (s.row m) 1 (e.ray i-1) ^^ s.row (m+1) (e.ray i-1)

theorem next (m : Nat) :
    frame (frame (s.row m) 1) (Receiver.spacing i-1)=s.row (m+1) := by
  have p := Nat.two_pow_pos i
  rw [row,row,←add,←add]
  congr 1
  unfold date Receiver.spacing
  rw [Nat.mul_succ (15*2^i) m]
  apply congrArg (frame e.seed)
  omega

theorem sameHigh (m : Nat) (k : Int) (l : e.ray i≤k) :
    s.row (m+2) k=s.row m k := by
  by_cases b : k=e.ray i
  · rw [b,row,row,(s.forever (m+2)).1,(s.forever m).1]
    unfold bit
    rw [show (m+2)%2=m%2 by omega]
  exact (s.high _ _ (by omega)).trans (s.high _ _ (by omega)).symm

theorem maskPeriod (m : Nat) : s.mask (m+2)=s.mask m := by
  let r := e.ray i
  have u : ∀ k>r-1,frame (s.row (m+2)) 1 k=frame (s.row m) 1 k :=
    fun k l => same (s.sameHigh m) _ k (by unfold r at l;omega)
  have d := xorFrame u (Receiver.spacing i-1)
  rw [s.next,s.next] at d
  rw [mask,mask]
  exact (show ∀ a b c d : Bool,(a ^^ c)=(b ^^ d) → (b ^^ a)=(d ^^ c) by decide)
    _ _ _ _ d

theorem low (x : Row) (r : Int) (a : x r=false) : toggled x r=x (r-1) := by
  rw [toggled,(pair x r).2,a]
  cases x (r-1) <;> cases x (r-2) <;> rfl

theorem transfer (m : Nat) (g : s.bit m=true) (y : Row)
    (h : ∀ k≥e.ray i,y k=frame (s.row m) 1 k) :
    toggled (frame y (Receiver.spacing i-1)) (e.ray i)=
      (y (e.ray i-1) ^^ s.mask m) := by
  have a := same h (Receiver.spacing i-1) _ (Int.le_refl _)
  have f : s.row (m+1) (e.ray i)=false := by
    rw [row,(s.forever (m+1)).1,s.alternating,g]
    rfl
  rw [s.next,f] at a
  have d := xorFrame (j:=e.ray i-1) (fun k l => h k (by omega)) (Receiver.spacing i-1)
  rw [s.next] at d
  rw [low _ _ a,mask]
  exact (show ∀ a b c d : Bool,(a ^^ b)=(c ^^ d) → a=(c ^^ (d ^^ b)) by decide)
    _ _ _ _ d

theorem reuse (m : Nat) (g : s.bit m=true) :
    frame (s.row m) 1 (e.ray i-1)=(!s.row m (e.ray i-1)) ∧
    toggled (s.row (m+1)) (e.ray i)=
      (frame (s.row m) 1 (e.ray i-1) ^^ s.mask (m%2)) := by
  have f := s.transfer m g _ (fun _ _ => rfl)
  rw [s.next] at f
  have b (n : Nat) : s.mask n=s.mask (n%2) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases u : n<2
      · rw [Nat.mod_eq_of_lt u]
      have w := s.maskPeriod (n-2)
      rw [Nat.sub_add_cancel (by omega)] at w
      rw [w,ih _ (by omega),show (n-2)%2=n%2 by omega]
  refine ⟨?_,by rw [←b];exact f⟩
  rw [row,(s.forever m).2.2.1,g]
  simp

end Spot

end Rule30.HeadShadow
