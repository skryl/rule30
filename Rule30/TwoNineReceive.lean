import Rule30.TwoNineSense

/-! The guarded output can directly start another nine-state computation.
Only the bit at the origin, its high neighbor, and the programmed lower
tape are used. The arbitrary eastern continuation need not be reset. -/
namespace Rule30.Two.Feedback.Nine.Receive
open Recurrent Control Packet Plan.Packed Routing.Op Stride
set_option Elab.async false

def commands := [37937,288470,288470,288470,288470,288470]
def load (y : Row) := Dense.load commands y
def label (b : Bool) : State := if b then 2 else 1
def active (s : State) := decide (s=2)

@[simp] theorem active_label (b : Bool) : active (label b)=b := by cases b <;> decide

def check (s : State) : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],n,a => decide (width s≤n) && agree (width s) a (packet s)
  | q::qs,(m,p)::ps,n,a =>
    let z := join 1 19 q a
    let u := evolve z 13
    let d := Stride.parse p
    (elapsed d == 13) && checkSteps u m (19+n) z d && check s qs ps m u
  | _,_,_,_ => false

theorem receive {s : State} {qs : List Nat} {ps : Dense.Steps}
    {x y : Row} {n a : Nat} (u : qs.all Dense.safe=true)
    (h : LeftEq x (Dense.load qs y)) (v : Has x 0 n a)
    (ok : check s qs ps n a=true) : Held (frame x qs.length) y s := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h,v.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (Dense.shielded u.1) h
      have z : Has x (-19) 19 q := f
      have t := Stride.sound (z.append v) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have k := g i hi
        change run x 13 (i+13-19)=_ at k
        rw [show i+13-19=i-6 by omega] at k
        exact k
      rw [List.length_cons,Nat.add_comm,frame_add]
      apply ih u.2 e _ ok.2
      intro i hi
      rw [t _ hi,frame];congr 1;omega

private def plans (b : Bool) : Dense.Steps :=
  if b then [(5,"33313"),(7,"33331"),(10,"13333"),(10,"33331"),(12,"33133"),(13,"33331")]
  else [(5,"13333"),(7,"33331"),(7,"33331"),(10,"13333"),(10,"33331"),(12,"33133")]

theorem safe : commands.all Dense.safe=true := by decide +kernel

private theorem checked (b : Bool) :
    check (label b) commands (plans b) 2 (2+(!b).toNat)=true := by decide +revert +kernel

theorem resume {x y : Row} {b : Bool} (h : Sense.Output x (load y) b) :
    Held (frame x 6) y (label b) := by
  apply receive safe h.lower _ (checked b)
  intro i hi
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · change _=x 0;rw [h.flag];cases b <;> rfl
  change _=x 1;rw [h.high];cases b <;> rfl

end Rule30.Two.Feedback.Nine.Receive
