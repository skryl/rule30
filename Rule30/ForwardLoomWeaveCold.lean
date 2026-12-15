import Rule30.ForwardLoomWeavePass

/-! The pending blocks carry the current phase without knowing
which of the two leading edges will arrive. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

def width : List Block → Nat
  | [] => 0
  | b::bs => span b+width bs

def offset : List Block → Nat
  | [] => 0
  | b::bs => skew b+offset bs

def time : List Block → Bool → Nat
  | [], _ => 0
  | b::bs, s => delay b s+time bs (shift b s)

def state : List Block → Bool → Bool
  | [], s => s
  | b::bs, s => state bs (shift b s)

def Cold (x : Row) (j : Int) (p : Nat) : List Block → Prop
  | [] => True
  | b::bs => Strip x (j-↑(span b)) (span b) (field b p) ∧
      Cold x (j-↑(span b)) (p+skew b) bs

def Hot (x : Row) (j : Int) (s : Bool) (bs : List Block) :=
  Cold x j (phase s) bs ∧ pulse x j s

variable {x : Row} {j : Int} {p q t : Nat} {b : Block} {bs : List Block}

theorem foot (h : Strip x j (span b) (field b p)) :
    Strip x j 2 (pair (p+skew b)) :=
  h.trim (by cases b <;> decide) (field_step b p).2.1

theorem Cold.step (h : Cold (frame x t) j p bs)
    (w : Strip (frame x t) j 2 (pair p)) :
    Cold (frame x (t+1)) j (p+1) bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    constructor
    · have z := Pace.join h.1 w (field_step b p).1
      exact z.next.trim (by omega) (field_step b p).2.2
    rw [show p+1+skew b=p+skew b+1 by omega]
    exact ih h.2 (foot h.1)

theorem Cold.adjust (h : Cold x j p bs) (e : p%34=q%34) : Cold x j q bs := by
  induction bs generalizing j p q with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    rw [field,←e]
    exact ⟨h.1,ih h.2 (by omega)⟩

theorem Cold.last (h : Cold x j p bs) (w : Strip x j 2 (pair p)) :
    Strip x (j-↑(width bs)) 2 (pair (p+offset bs)) := by
  induction bs generalizing j p with
  | nil => simpa [width,offset]
  | cons b bs ih =>
    rw [Cold] at h
    rw [width,offset,←Nat.add_assoc,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih h.2 (foot h.1)

theorem Cold.wait (h : Cold x j p bs)
    (w : ∀ r, r<t → Strip (frame x r) j 2 (pair (p+r))) :
    Cold (frame x t) j (p+t) bs := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact h
  | succ t ih =>
    rw [←Nat.add_assoc]
    exact (ih fun r hr => w r (by omega)).step (w t (by omega))

theorem phase_time (bs : List Block) (s : Bool) :
    (phase s+offset bs+time bs s)%34=phase (state bs s)%34 := by
  induction bs generalizing s with
  | nil => simp [offset,time,state]
  | cons b bs ih =>
    rw [offset,time,state]
    have := ih (shift b s)
    have := align b s
    omega

end Rule30.ForwardLoom.Weave
