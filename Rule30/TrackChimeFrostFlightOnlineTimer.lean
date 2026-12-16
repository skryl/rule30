import Rule30.TrackChimeFrostFlightOnlineShadow

/-! On every candidate triple, send a half-speed pulse followed by
a unit-speed pulse. They meet exactly on the third sample. On an
empty triple the contact saves the distance to the tail. A slow
cursor launched at the command reaches it strictly later. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive travel (n k : Nat) : Nat → Nat → Prop
  | first : travel n k 0 n
  | next {j t} : travel n k j t → travel n k (j+1) (t+k)

theorem distance (n k j t : Nat) : travel n k j t ↔ t=n+j*k := by
  constructor
  · intro h
    induction h with
    | first => simp
    | next _ ih => rw [ih,Nat.succ_mul,Nat.add_assoc]
  rintro rfl
  induction j with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact .first
  | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc];exact .next ih

def contact (a b c d : Nat) := travel a 2 d c ∧ travel b 1 d c

theorem meetAt (a b c d : Nat) :
    contact a b c d ↔ b=a+d ∧ c=b+d := by
  rw [contact,distance,distance,Nat.mul_one]
  omega

theorem meeting {w u : Word} {i n b c s r : Nat} (g : At w i u n)
    (h : Triple (seed w) (marker i) n b c s r) : contact n b c (unitAt i) := by
  rw [meetAt]
  have := gap _ _ _ _ g h
  omega

/-- At j ticks after the later launch and before contact, the
pursuer is at j. The first pulse is strictly farther east. -/
theorem separation (a b c d j : Nat) (h : contact a b c d) (l : b+j<c) :
    j<(b+j-a)/2+((b+j-a)%2) := by
  rw [meetAt] at h
  omega

def select (x : Row) (q : Mark) (n k y : Nat) :=
  (k=0 ∧ y=n) ∨
    (3≤k ∧ ∃a b c d,Walk x q n a b c ∧ contact a b c d ∧ c<y ∧ travel n k d y)

theorem minimum (a : Word) : Snap.pack a=0 ∨ 3≤Snap.pack a := by
  rcases digits a with l|⟨_,_,_⟩
  · exact .inl l
  exact .inr (by omega)

theorem classify {w u : Word} {i n : Nat} (g : At w i u n) (a : Word) (y : Nat) :
    select (seed w) (marker i) n (Snap.pack a) y ↔ y=n+Snap.pack a*period i u := by
  constructor
  · rintro (⟨h,e⟩|⟨_,t,b,c,d,h,e,_,j⟩)
    · rw [h,e,Nat.zero_mul,Nat.add_zero]
    obtain ⟨_,s,_⟩ := (walk _ g _ _ _).mp h
    have v := (meetAt _ _ _ _).mp e
    rw [distance] at j
    rw [j,Nat.mul_comm d,show d=period i u by omega]
  rintro rfl
  rcases minimum a with e|e
  · exact .inl ⟨e,by rw [e,Nat.zero_mul,Nat.add_zero]⟩
  right
  let d := period i u
  have z : age w≤d := by
    have l : 1+Snap.pack u≤8^u.length := by have := Snap.within u;omega
    have f := Nat.mul_le_mul_right (unitAt i) l
    rw [←show age w+n=(1+Snap.pack u)*unitAt i from g] at f
    exact Nat.le_trans (Nat.le_add_right _ _) f
  let t := d-age w
  have b : age w+t=d := by unfold t;omega
  refine ⟨e,t,t+d,t+d+d,d,(walk _ g _ _ _).mpr ⟨b,rfl,rfl⟩,
    (meetAt _ _ _ _).mpr ⟨rfl,rfl⟩,?_,?_⟩
  · have j := Nat.mul_le_mul_right d e
    have p : 0<age w := by unfold age;omega
    change t+d+d<n+Snap.pack a*d
    omega
  rw [distance,Nat.mul_comm d]

theorem early (n k d y u : Nat) (e : travel n k d y) (p : 0<k) (l : n≤u) (h : u<y) :
    (u-n)/k<d := by
  rw [distance] at e
  rw [Nat.div_lt_iff_lt_mul p]
  omega

end Rule30.TrackChime.Frost.Flight.Online
