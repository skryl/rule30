import Rule30.CompassBellCrestPaddedSignal

/-!
Decode the raw word and depth from the passive reader's output.
The recovered depth and original word suffice to evaluate the
whole padded source frame. Neither detector calls this decoder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
open Pulse (Word)
open Plan (Target)
open Plan.Target (window)
open Aligned (Fits Before frame)

def extract : Word → Word
  | x::_::_::w => x::extract w
  | _ => []

theorem unpacked (w : Word) : extract (Aligned.archive w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [Aligned.archive,extract,ih]

theorem saved (u w : Word) :
    (Aligned.image u w).drop (3*u.length)=Aligned.archive w := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [Aligned.image,List.length_cons,show 3*(u.length+1)=3*u.length+3 by omega]
    exact ih

variable (p : Target)

def lengthOf (z : Word) := z.length/3/(blocks p p.prog.size+1)
def original (z : Word) := extract (z.drop (3*(z.length/3-lengthOf p z)))

theorem length (w : Word) : lengthOf p (address p w)=w.length := by
  rw [lengthOf,assigned,Nat.mul_div_cancel_left _ (by decide),offset]
  by_cases h : w.length=0
  · rw [h,Nat.add_zero,Nat.max_eq_left (by omega),Nat.one_mul,Nat.div_eq_of_lt (by omega)]
  rw [Nat.max_eq_right (by omega),←Nat.mul_succ,Nat.mul_div_cancel _ (by omega)]

theorem input (w : Word) : original p (address p w)=w := by
  rw [original,length,assigned,Nat.mul_div_cancel_left _ (by decide),Nat.add_sub_cancel,
    ←counted,address]
  change extract ((Aligned.image (requests p w) w).drop (3*(requests p w).length))=_
  rw [saved,unpacked]

def depth (w : Word) (k : Nat) :=
  ((List.range (k+1)).find? (fun d => decide (offset p w d=k))).getD 0

theorem generation (w : Word) (d : Nat) : depth p w (offset p w d)=d := by
  have h : (List.range (offset p w d+1)).find?
      (fun i => decide (offset p w i=offset p w d))=some d := by
    rw [List.find?_range_eq_some,List.mem_range]
    refine ⟨decide_eq_true rfl,Nat.lt_succ_of_le (lower p w d),?_⟩
    intro j l
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    exact Nat.ne_of_lt (ordered p w l)
  rw [depth,h];rfl

def result (r : Word × Nat) : p.Frame :=
  let w := original p r.1
  frame p (p.start w) (depth p w r.2)

def read (v : Word) := (Scope.recover v).map (result p)

theorem decoded (w : Word) (d : Nat) :
    result p (address p w,offset p w d)=frame p (p.start w) d := by
  simp only [result,input,generation]

variable {p} {w : Word} {d : Nat}

theorem complete (a : Fits p) (h : Before p (p.start w) d)
    {R : Nat} (l : Scope.radius (address p w) (offset p w d)≤R) :
    read p (window (scene p w d) R)=some (frame p (p.start w) d) := by
  rw [read,scene,Scope.complete (live a h) l]
  exact congrArg some (decoded p w d)

theorem sound (a : Fits p) (h : Before p (p.start w) d) (R : Nat) :
    read p (window (scene p w d) R)=some (frame p (p.start w) d) ∨
    read p (window (scene p w d) R)=none := by
  rw [read,scene]
  rcases Scope.sound (live a h) R with e|e
  · rw [e];exact .inl (congrArg some (decoded p w d))
  rw [e];exact .inr rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
