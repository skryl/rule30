import Rule30.BobbinLogicReturnNormalTwo
import Rule30.BobbinLogicReturnPowerRatio

/-! An arbitrarily placed factor of a representative's normalized
profile must fit inside the available support of the represented action.
A sufficiently large price for a constant run consequently controls
how much the representative can shrink at any one phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Price
open Action (act below rep)
open Stack (Same)
open Energy (mass alive sum)
open Branch (sec)
set_option Elab.async false

variable {a b w : Tape} {n k : Nat} {p : Digit}

def Contains (w v : Tape) := ∃ l r : Tape, w = l ++ v ++ r

theorem measure (e : Same a b) (g : Contains b w) (n : Nat) :
    Energy.count n alive w ≤ Energy.count n alive a := by
  obtain ⟨l,r,rfl⟩ := g
  apply Power.shifted (l:=l)
  intro s _
  by_cases z : mass (below a s)=0
  · have h := Stack.Countdown.empty (e.sectionAt s) z
    rw [Action.below.product,Action.below.product,Energy.mass.join,Energy.mass.join] at h
    unfold alive
    rw [if_pos (show mass (below w (act l s))=0 by omega)]
    exact Nat.zero_le _
  unfold alive
  rw [if_neg z]
  split <;> decide

theorem translated (g : Contains (sec b p) w) (i : Digit) :
    Contains (sec b (i+p)) (move i w) := by
  obtain ⟨l,r,h⟩ := g
  refine ⟨move i l,move i r,?_⟩
  rw [Normal.add,h]
  simp only [move,List.map_append]

theorem charge (e : Same a b) (g : Contains (sec b p) w) (n : Nat) :
    sum (fun i => Energy.count n alive (move i w)) ≤ Energy.count (n+1) alive a := by
  rw [Energy.count,←Power.rotate p (fun i => Energy.count n alive (sec a i))]
  exact Energy.sum.mono fun i => measure (e.sectionAt [i+p]) (translated g i) _

theorem block (i d : Digit) (k : Nat) :
    move i (rep [d] k) = rep [i+d] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,move,List.map_append,rep]
    exact congrArg (List.cons (i+d)) ih

theorem run (e : Same a b) (g : Contains (sec b p) (rep [3] k)) (n : Nat) :
    Energy.count (n+1) alive (rep [0] k) ≤ Energy.count (n+1) alive a := by
  have h := charge e g n
  simp only [block, Power.rotate 3 (fun i => Energy.count n alive (rep [i] k))] at h
  rw [Energy.count]
  have q : Branch.Quiet [0] := by unfold Branch.Quiet; decide
  simp only [Branch.sec.rep q,(show ∀i : Digit,sec [0] i=[i] by decide)]
  exact h

theorem prepend {v l : Tape} (g : Contains v w) : Contains (l++v) w := by
  obtain ⟨x,y,rfl⟩ := g
  exact ⟨l++x,y,by simp only [List.append_assoc]⟩

theorem shortRun {t : Nat} (g : ¬Contains (rep [3] t ++ w) (rep [3] k)) : t < k := by
    apply Nat.lt_of_not_ge
    intro z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le z
    exact g ⟨[],rep [3] j ++ w,by rw [Action.rep.add,List.nil_append,List.append_assoc]⟩

theorem few (w : Tape) (t : Nat) (g : ¬Contains (rep [3] t ++ w) (rep [3] k)) :
    t + w.length + 1 ≤ k * (mass w + 1) := by
  induction w generalizing t with
  | nil => have u := shortRun g;rw [List.length_nil,mass,Nat.zero_add,Nat.mul_one];omega
  | cons d w ih =>
    rw [List.length_cons,mass]
    by_cases a : d=3
    · subst d
      have e : rep [3] (t+1) ++ w=rep [3] t ++ (3::w) := by
        rw [Action.rep.add,List.append_assoc];rfl
      have z := ih (t+1) (by rwa [e])
      rw [show (put 0 3).length=0 by rfl,Nat.zero_add]
      omega
    have z := ih 0 (fun e => g (prepend (l:=rep [3] t) (prepend (l:=[d]) e)))
    have u := shortRun g
    have l := Nat.mul_le_mul_left k
      ((show ∀d : Digit,d≠3 → 1≤(put 0 d).length by decide) d a)
    rw [Nat.mul_one] at l
    rw [Nat.add_assoc (put 0 d).length,Nat.mul_add]
    omega

theorem step (e : Same a b) (p : Digit)
    (h : Energy.count (n+1) alive a < Energy.count (n+1) alive (rep [0] k)) :
    mass b + 1 ≤ k * (mass (sec b p)+1) := by
  have g := few (k:=k) (sec b p) 0
    (fun z => Nat.not_le_of_gt h (run (p:=p) e z n))
  rwa [Nat.zero_add,Energy.mass.length] at g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Price
