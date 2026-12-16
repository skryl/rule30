import Rule30.DoubleRelayBobbinTrackQuietSpareRaceAnd

/-! Both editable literals recur at fresh positions during flight.
This is an invariant of the raw evolving row before the meeting.
A positive eastern input has an unrestricted continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
open Watched.Control.Seven.Edge.Shore (stripe Fixed Gap)
set_option Elab.async false

def L (m : Nat) : Int := -2*↑m
def R (m : Nat) : Int := 2*↑m

structure Flight (x : Row) (m : Nat) (b c : Bool) : Prop where
  left : Fixed x (L m-1)
  data : x (L m)=b
  gap : ∀i,L m<i → i<R m → x i=false
  mark : x (R m)=c
  clear : c=false → ∀i,R m<i → i≤R m+2 → x i=false

variable {x : Row} {m : Nat} {b c : Bool}

theorem installed (p : 0<m) (z : Row) : Flight (arm m b c z) m b c := by
  have a := inputs m b c z p
  refine ⟨fun i l => if_pos (by unfold L at l;omega),a.1,?_,a.2,?_⟩
  · intro i l u
    unfold L at l;unfold R at u
    rw [arm,if_neg (by omega),if_neg (by omega),if_pos u]
  intro _ i l u
  unfold R at l u
  rw [arm,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos u]

theorem Flight.lower (h : Flight x m b c) : Fixed x (-2*↑(front m b)) := by
  intro i l
  rcases (show i≤L m-1 ∨ i=L m by unfold front L at *;split at l <;> omega) with g|rfl
  · exact h.left i g
  rw [h.data,stripe,decide_eq_true (by unfold L;omega)]
  cases b
  · simp only [L,front,Bool.false_eq_true,↓reduceIte] at l
    omega
  rfl

theorem Flight.zero (h : Flight x m b c) (i : Int) (l : -2*↑(front m b)<i) (u : i<R m) :
    x i=false := by
  by_cases a : L m<i
  · exact h.gap _ a u
  cases b
  · simp only [front,Bool.false_eq_true,↓reduceIte] at l
    by_cases d : i=L m
    · rw [d,h.data]
    rw [h.left _ (by omega),stripe,decide_eq_false (by unfold L at *;omega)]
  exact False.elim (a l)

theorem Flight.high (h : Flight x m b true) : Across x (front m b) m :=
  ⟨by omega,h.lower,h.zero,h.mark⟩

theorem Flight.low (h : Flight x m b false) :
    ∀s,run x s 0=decide (2*front m b≤s) := by
  apply absent h.lower
  intro i l u
  by_cases g : i<R m
  · exact h.zero _ l g
  by_cases d : i=R m
  · rw [d,h.mark]
  have : front m b≤m+1 := by unfold front;split <;> omega
  exact h.clear rfl _ (by omega) (by unfold R;omega)

theorem Flight.test (h : Flight x m b c) (p : 0<m) :
    seen x ↔ (b && c)=true := by
  cases c
  · refine iff_of_false ?_ (by simp)
    rintro ⟨s,u,v⟩
    rw [h.low,decide_eq_true_eq] at u
    rw [h.low,decide_eq_true (by omega)] at v
    contradiction
  rw [h.high.test p]
  cases b <;> simp [front] <;> omega

theorem Flight.ground (h : Flight x m b c) (s : Nat) (l : s<2*m) : run x s 0=false := by
  cases c
  · rw [h.low,decide_eq_false (by unfold front;split <;> omega)]
  exact h.high.clear _ (by unfold front;split <;> omega) l

private theorem Flight.grow (h : Flight x (m+1) b c) (p : 0<m) :
    Fixed (run x 2) (-2*↑(front m b)) := by
  rw [show (-2:Int)*↑(front m b)= -2*↑(front (m+1) b)+2 by
    unfold front;cases b <;> simp <;> omega]
  apply h.lower.grow (by omega)
  intro i l u
  apply h.zero _ l
  unfold R front at *
  split at u <;> omega

theorem Flight.step (h : Flight x (m+1) b c) (p : 0<m) :
    Flight (run x 2) m b c := by
  have d := h.grow p
  have z (i : Int) (l : L m<i) (u : i<R m) : run x 2 i=false := by
    have e : run (fun _ => false) 2 i=false := rfl
    rw [←e]
    exact light_cone (fun j a v => h.gap j (by unfold L at *;omega) (by unfold R at *;omega))
  have a (i : Int) (l : i≤L m-1) : run x 2 i=stripe i := by
    by_cases w : i≤ -2*↑(front m b)
    · exact d _ w
    have u : b=false := by cases b <;> simp [front,L] at * <;> omega
    have r : i=L m-1 := by unfold front L at *;split at w <;> omega
    have v : run (fun _ => false) 2 i=false := rfl
    rw [stripe,decide_eq_false (by unfold L at r;omega),←v]
    apply light_cone
    intro j l e
    by_cases below : j≤L (m+1)-1
    · rw [h.left _ below,stripe,decide_eq_false (by unfold L at *;omega)]
    have q : L (m+1)≤j := by unfold L at *;omega
    by_cases eq : j=L (m+1)
    · rw [eq,h.data,u]
    exact h.gap _ (by omega) (by unfold L R at *;omega)
  refine ⟨a,?_,z,?_,?_⟩
  · cases b
    · have e : run (fun _ => false) 2 (L m)=false := rfl
      rw [←e]
      apply light_cone
      intro i l u
      by_cases e : i=L (m+1)
      · rw [e,h.data]
      exact h.gap _ (by unfold L at *;omega) (by unfold L R at *;omega)
    rw [d _ (by simp [L,front]),stripe,decide_eq_true (by unfold L;omega)]
  · have q : Rule30.step x (R m)=false := by
      rw [Rule30.step,h.gap _ (by unfold L R;omega) (by unfold R;omega),
        h.gap _ (by unfold L R;omega) (by unfold R;omega),
        h.gap _ (by unfold L R;omega) (by unfold R;omega)]
      rfl
    have w : Rule30.step x (R m-1)=false := by
      rw [Rule30.step,h.gap _ (by unfold L R;omega) (by unfold R;omega),
        h.gap _ (by unfold L R;omega) (by unfold R;omega),
        h.gap _ (by unfold L R;omega) (by unfold R;omega)]
      rfl
    change Rule30.step (Rule30.step x) (R m)=_
    rw [Rule30.step,q,w,Rule30.step,h.gap _ (by unfold L R;omega) (by unfold R;omega),
      h.gap _ (by unfold L R;omega) (by unfold R;omega),show R m+1+1=R (m+1) by unfold R;omega,h.mark]
    cases c <;> rfl
  intro u i l v
  have e : run (fun _ => false) 2 i=false := rfl
  rw [←e]
  apply light_cone
  intro j g w
  rcases Int.lt_trichotomy j (R (m+1)) with k|k|k
  · exact h.gap _ (by unfold L R at *;omega) k
  · rw [k,h.mark,u]
  exact h.clear u j k (by unfold R at *;omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
