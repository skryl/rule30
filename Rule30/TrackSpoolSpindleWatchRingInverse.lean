import Rule30.TrackSpoolSpindleWatchRingPeriod

/-!
A finite western rewind preserves ultimate periodicity. One inverse
tick is a transducer with four internal states. At boundaries of
sufficiently many periods, two states coincide.
-/
namespace Rule30.TrackSpool.Spindle.StripPlan.Ring
open HiddenTile.Restart (ladder rewind)
set_option maxHeartbeats 5200000

def Regular {α : Type} (v : Nat → α) := ∃m d,0<d ∧ ∀i,m≤i → v (i+d)=v i

variable {α : Type} {v : Nat → Bool} {p : Plan}

theorem multiples (f : Nat → α) {m d : Nat} (g : ∀i,m≤i → f (i+d)=f i)
    (k i : Nat) : f (m+d*k+i)=f (m+i) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ,show m+(d*k+d)+i=m+d*k+i+d by omega,g _ (by omega),ih]

def tag (s : Bool × Bool) := s.1.toNat+2*s.2.toNat

theorem Regular.ladder (h : Regular v) (q : Nat) :
    Regular (fun i => (HiddenTile.Restart.ladder q v (i+1)).1) := by
  obtain ⟨m,d,z,g⟩ := h
  let a := HiddenTile.Restart.ladder q v
  have t : ∀x : Bool × Bool,tag x<4 := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  have f : ∀x y : Bool × Bool,tag x=tag y → x=y := by
    rintro ⟨b,c⟩ ⟨x,y⟩
    cases b <;> cases c <;> cases x <;> cases y <;> decide
  obtain ⟨i,j,l,_,e⟩ := Cascade.duplicate 4 (fun i => tag (a (m+d*i)))
    (fun _ => t _)
  have u := f _ _ e
  have r (k : Nat) : a (m+d*i+k)=a (m+d*j+k) := by
    induction k with
    | zero => exact u
    | succ k ih =>
      change HiddenTile.Station.prepend (a (m+d*i+k)) (v (m+d*i+k))=
        HiddenTile.Station.prepend (a (m+d*j+k)) (v (m+d*j+k))
      rw [ih,multiples v g i k,multiples v g j k]
  have f := Nat.mul_lt_mul_of_pos_left l z
  refine ⟨m+d*i,d*j-d*i,by omega,?_⟩
  intro t u
  have y := r (t-(m+d*i)+1)
  rw [show m+d*i+(t-(m+d*i)+1)=t+1 by omega,
    show m+d*j+(t-(m+d*i)+1)=t+(d*j-d*i)+1 by omega] at y
  exact congrArg Prod.fst y.symm

theorem Regular.before (h : Regular v) (q : Nat → Nat) (r t : Nat) :
    Regular (rewind q r t v) := by
  induction t generalizing r with
  | zero => exact h
  | succ t ih => exact (ih (r+1)).ladder (q r)

theorem regularField {s l : Nat} (h : Eventual p s l) (u : Nat) :
    Regular (field p u) := by
  obtain ⟨m,d,r,_,f⟩ := periodic h
  refine ⟨m,d,r,?_⟩
  intro i z
  have e := f u (i-m)
  rwa [Nat.add_sub_of_le z] at e

end Rule30.TrackSpool.Spindle.StripPlan.Ring
