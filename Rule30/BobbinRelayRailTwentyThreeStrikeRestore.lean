import Rule30.BobbinRelayRailTwentyThreeStrikeWindow

/-! At common times for every array, preserve a chosen finite collection of digits, apply any desired XOR mask, then restore exactly those original digits. In parallel the three current control operands perform any specified triangular gate. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {i j n t : Nat} {a b w : Data}

def retained (t n : Nat) (w : Data) :=
  ∀a : Data,∀i<n,let d := depth (i+1)
    pins 0 t a d=a d ∧ pins 0 (t+1) a d=(a d ^^ w i) ∧ pins 0 (t+2) a d=a d

theorem restore (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) (w : Data) (n : Nat) :
    ∃s,∀m,let t := s+clockSize (depth n)*m
      Three.applies t p q r ∧ retained t n w := by
  obtain ⟨s,g⟩ := together p q r (fun _ => false) w (fun _ => false) n
  refine ⟨s,fun m => ⟨(g m).1,?_⟩⟩
  intro a i u
  simpa only [triple,Bool.xor_false] using (g m).2 a i u

def install (a w : Data) : Nat → Data
  | 0 => a
  | n+1 => ArrayBit.set (install a w n) (depth (n+1)) (w n)

def payload (a w : Data) (n : Nat) :=
  (List.range (depth n+1)).map (install a w n)

theorem strict (l : i<j) : depth i<depth j :=
  Nat.lt_of_lt_of_le (depthStep i) (depthBound l)

theorem accepted (a w : Data) (l : i<n) :
    install a w n (depth (i+1))=w i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [install,ArrayBit.set]
    by_cases p : i=n
    · subst i;rw [if_pos rfl]
    have b := strict (show i+1<n+1 by omega)
    rw [if_neg (Nat.ne_of_lt b),ih (by omega)]

theorem front (a w : Data) (n : Nat) (l : j<3) : install a w n j=a j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2<depth (n+1) := strict (show 0<n+1 by omega)
    rw [install,ArrayBit.set,if_neg (by omega),ih]

theorem atDigit (a w : Data) (l : j≤depth n) :
    store (payload a w n) j=install a w n j := by
  have z : j<(payload a w n).length := by simp [payload];omega
  rw [store,List.getElem?_eq_getElem z]
  simp [payload]

theorem independentInputs (t n : Nat) (b w : Data) :
    let s := payload (undo 0 t b) w n
    (∀j<3,pins 0 t (store s) j=b j) ∧ (∀i<n,store s (depth (i+1))=w i) := by
  let a := undo 0 t b
  have e : ∀j<3,store (payload a w n) j=a j := by
    intro j l
    have d : 2≤depth n := depthBound (Nat.zero_le _)
    rw [atDigit _ _ (by omega),front _ _ _ l]
  refine ⟨fun j l => (preserve 0 t e j l).trans (congrFun (right 0 t b) j),?_⟩
  intro i h
  rw [atDigit _ _ (depthBound h),accepted _ _ h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
