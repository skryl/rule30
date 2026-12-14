import Rule30.ForwardQuarterTurn

/-!
The change mask of one ray cannot have the five-tick word 00100.
Consequently at a mask difference, its active phase has another
active tick within two ticks before or after. A three-tick test
therefore always has the support needed for a quarter turn.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (flipSite)

def drive (x : Tape) (u : Nat) := x (u-1) || x (u-2)
def pulse (x : Tape) (u t : Nat) := drive (steps x t) u
def four (x : Tape) (u t : Nat) : Four :=
  ⟨steps x t u, steps x (t+1) u, steps x (t+2) u, steps x (t+3) u⟩

variable {u t p i j : Nat} {x y : Tape}

theorem update (x : Tape) (h : 2≤u) : push x u=(x u ^^ drive x u) := by
  match u with
  | 0 | 1 => omega
  | _+2 => rfl

theorem change (x : Tape) (h : 2≤u) (t : Nat) :
    pulse x u t=(steps x t u ^^ steps x (t+1) u) := by
  rw [steps,update _ h,←Bool.xor_assoc]
  simp [pulse]

theorem get (x : Tape) (u t : Nat) (e : i≤3) :
    (four x u t).get i=steps x (t+i) u := by
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => omega

theorem change_at (x : Tape) (h : 2≤u) (t : Nat) (e : i<3) :
    (four x u t).change i=pulse x u (t+i) := by
  rw [Four.change,get _ _ _ (by omega),get _ _ _ (by omega),change _ h]
  rfl

/- A mask cannot be high only at the middle of five ticks. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem supported (x : Tape) (h : 10≤u) (a : pulse x u 2=true) :
    (pulse x u 0 || pulse x u 1 || pulse x u 3 || pulse x u 4)=true := by
  obtain ⟨n,e⟩ : ∃ n, u=n+10 := ⟨u-10,by omega⟩
  subst u
  revert a
  change ((steps x 2 (n+9) || steps x 2 (n+8))=true → _)
  have v : ∀ t, pulse x (n+10) t=(steps x t (n+9) || steps x t (n+8)) := fun _ => rfl
  simp only [v,steps,push]
  generalize x (n+9)=a
  generalize x (n+8)=b
  generalize x (n+7)=c
  generalize x (n+6)=d
  generalize x (n+5)=e
  generalize x (n+4)=f
  generalize x (n+3)=g
  generalize x (n+2)=i
  generalize x (n+1)=j
  generalize x n=k
  revert a b c d e f g i j k
  decide +kernel

theorem neighbor (x : Tape) (h : 10≤u) (e : 2≤t) (a : pulse x u t=true) :
    (pulse x u (t-2) || pulse x u (t-1) || pulse x u (t+1) || pulse x u (t+2))=true := by
  have v (i : Nat) : pulse (steps x (t-2)) u i=pulse x u (t-2+i) := by
    rw [pulse,pulse,steps_add]
  have k := supported (steps x (t-2)) h (by rw [v,show t-2+2=t by omega,a])
  simpa only [v,Nat.add_zero,show t-2+1=t-1 by omega,show t-2+3=t+1 by omega,
    show t-2+4=t+2 by omega] using k

theorem eligible_near (x y : Tape) (h : 10≤u) (e : 2≤t)
    (a : pulse x u t≠pulse y u t) :
    support (four x u t) (four y u t) 0 1 2=true ∨
    support (four x u (t-2)) (four y u (t-2)) 2 0 1=true := by
  simp only [support,diff,change_at _ (by omega : 2≤u) _ (by decide : 0<3),
    change_at _ (by omega : 2≤u) _ (by decide : 1<3),
    change_at _ (by omega : 2≤u) _ (by decide : 2<3),Nat.add_zero,
    show t-2+1=t-1 by omega,show t-2+2=t by omega]
  cases g : pulse x u t
  · have z := show pulse y u t=true by cases r : pulse y u t <;> simp_all
    have v := neighbor y h e z
    simp [z] at *
    rcases v with (((w|w)|w)|w) <;> simp [w]
  have z := show pulse y u t=false by cases r : pulse y u t <;> simp_all
  have v := neighbor x h e g
  simp [z] at *
  rcases v with (((w|w)|w)|w) <;> simp [w]

end Rule30.ForwardQuarter
