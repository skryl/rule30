import Rule30.BobbinLogicReturnPower

/-! At every depth the smallest power support of any productive
word is attained by one digit 0. This also gives an exact recursion
for that lower bound. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (rep)
open Branch (sec)
open Energy (mass sum)
set_option Elab.async false

theorem rotate (d : Digit) (f : Digit → Nat) : sum (fun i => f (i+d))=sum f := by
  have e : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by decide +revert
  rcases e with rfl|rfl|rfl|rfl|rfl
  · rfl
  · change f 1+f 2+f 3+f 4+f 0=f 0+f 1+f 2+f 3+f 4
    omega
  · change f 2+f 3+f 4+f 0+f 1=f 0+f 1+f 2+f 3+f 4
    omega
  · change f 3+f 4+f 0+f 1+f 2=f 0+f 1+f 2+f 3+f 4
    omega
  change f 4+f 0+f 1+f 2+f 3=f 0+f 1+f 2+f 3+f 4
  omega

theorem plain {w : Tape} (h : mass w=0) (p : Digit) :
    Normal.move p w=rep [p+3] w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [mass] at h
    have e : a=3 := (show ∀x : Digit,(put 0 x).length=0 → x=3 by decide) a (by omega)
    subst a
    rw [List.length_cons,rep,Normal.move,List.map_cons,←Normal.move,ih (by omega)]
    rfl

theorem special {w : Tape} {p : Digit} (h : mass (sec w p)=0) (i : Digit) :
    sec w i=rep [i+(3-p)] (mass w) := by
  have d := plain h (i-p)
  rw [←Normal.add,Energy.mass.length,
    (show ∀i j : Digit,i-j+j=i by decide),
    (show ∀i j : Digit,i-j+3=i+(3-j) by decide)] at d
  exact d

theorem numbered (n : Nat) : volume (n+1) [0]=sum (fun i => volume n [i]) := by
  rw [still n (show Branch.Quiet [0] by unfold Branch.Quiet;decide)]
  simp only [(show ∀i : Digit,sec [0] i=[i] by decide)]

theorem oneLoss {u : Tape} {p : Digit} (h : mass (sec (rep u 5) p)=0)
    (g : 0<mass u) (n : Nat) : volume (n+1) u=volume (n+1) [0] := by
  have a : 0<mass (rep u 5) := by rw [Energy.mass.repEq];omega
  rw [first,numbered]
  simp only [special h,stable _ _ a]
  exact rotate (3-p) (fun i => volume n [i])

theorem minimum (n : Nat) {u : Tape} (g : 0<mass u) :
    volume n [0]≤volume n u := by
  induction n generalizing u with
  | zero =>
    rw [zero,zero,Energy.alive,if_neg (by decide),Energy.alive,if_neg (Nat.ne_of_gt g)]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases z : ∃p,mass (sec (rep u 5) p)=0
    · obtain ⟨p,h⟩ := z
      exact Nat.le_of_eq (oneLoss h g n).symm
    apply Nat.le_trans (delayed n _)
    rw [first]
    have e : 5*volume n [0]=sum (fun _ => volume n [0]) := by simp only [sum];omega
    rw [e]
    exact Energy.sum.mono (fun i => ih (Nat.pos_of_ne_zero (fun h => z ⟨i,h⟩)))

theorem shift (n : Nat) (i : Digit) :
    i.val<3 → volume n [i]=volume n [0] := by
  intro l
  cases n with
  | zero =>
    rw [zero,zero]
    exact (show ∀i : Digit,i.val<3 → Energy.alive [i]=Energy.alive [0] by decide) i l
  | succ n =>
    apply oneLoss (p:=3-(put 0 i).headD 0)
    · exact (show ∀i : Digit,i.val<3 → mass (sec (rep [i] 5) (3-(put 0 i).headD 0))=0
        by decide +kernel) i l
    exact (show ∀i : Digit,i.val<3 → 0<mass [i] by decide) i l

theorem recurrence (n : Nat) :
    volume (n+1) [0]=3*volume n [0]+volume n [4] := by
  have e := Energy.count.mono n (rep [3] (5^n)) Energy.alive.le
  rw [Energy.count.massEq,Energy.mass.repEq,show mass [3]=0 by rfl,
    Nat.mul_zero,Nat.mul_zero] at e
  change volume n [3]≤0 at e
  rw [numbered,sum,shift n 1 (by decide),shift n 2 (by decide)]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
