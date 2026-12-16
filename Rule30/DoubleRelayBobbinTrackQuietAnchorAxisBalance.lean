import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisCount

/-! Moving forward by one step copies the upper half of the
previous cube into the lower half. Somewhere along an anti-period
the two colors each cover at least a quarter of the cube. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


theorem major (n : Nat) (u : Nat → Nat) :
    ∃j<n+1,total (n+1) u≤(n+1)*u j := by
  induction n generalizing u with
  | zero => exact ⟨0,by decide,by rw [total,total,Nat.one_mul,Nat.add_zero];omega⟩
  | succ n ih =>
    obtain ⟨j,b,h⟩ := ih (fun i => u (i+1))
    rw [total]
    by_cases a : u 0≤u (j+1)
    · refine ⟨j+1,by omega,?_⟩
      rw [Nat.succ_mul]
      omega
    refine ⟨0,by omega,?_⟩
    have e := Nat.mul_le_mul_left (n+1) (show u (j+1)≤u 0 by omega)
    rw [Nat.succ_mul]
    omega

def Good (n : Nat) (f : Paint) :=
  2^n≤4*mass n f ∧ 4*mass n f≤3*2^n

def Sweep (f : Nat → Paint) := ∀i,side (f i) true=side (f (i+1)) false
def Anti (f : Nat → Paint) (p : Nat) := ∀i w,f (i+p) w= !f i w

theorem balance (n : Nat) {p : Nat} {f : Nat → Paint} (s : Sweep f) (a : Anti f p) :
    ∃i≤p,Good (n+1) (f i) := by
  have half (i : Nat) :
      mass (n+1) (f i)≤mass (n+1) (f (i+1))+2^n ∧
      mass (n+1) (f (i+1))≤mass (n+1) (f i)+2^n := by
    rw [split,split,s]
    have := cap n (side (f i) false)
    have := cap n (side (f (i+1)) true)
    omega
  by_cases h : ∃i≤p,Good (n+1) (f i)
  · exact h
  have bad (i : Nat) (e : i≤p) : 4*mass (n+1) (f i)<2^(n+1) ∨ 3*2^(n+1)<4*mass (n+1) (f i) := by
    by_cases v : 2^(n+1)≤4*mass (n+1) (f i)
    · exact .inr (Nat.lt_of_not_ge (fun r => h ⟨i,e,v,r⟩))
    exact .inl (Nat.lt_of_not_ge v)
  have chain (i : Nat) (l : i≤p) :
      (2^(n+1)≤4*mass (n+1) (f i)) ↔ (2^(n+1)≤4*mass (n+1) (f 0)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have u := half i
      have v := bad i (by omega)
      have w := bad (i+1) l
      rw [←ih (by omega)]
      rw [Nat.pow_succ] at v w ⊢
      omega
  have t := chain p (Nat.le_refl p)
  have e := complement (n+1) (f 0)
  have u : f p=fun w => !f 0 w := by simpa using funext (a 0)
  rw [←u] at e
  have l := bad 0 (by omega)
  have r := bad p (Nat.le_refl p)
  omega

def favor (u v : Paint) : Paint := fun w => !u w && v w
def accept (f : Paint) (j : Nat) := favor (axis f j false) (axis f j true)
def labels (n : Nat) (f : Paint) (j : Nat) := (words n).filter (accept f j)

private theorem parts (n : Nat) (u v : Paint) :
    mass n (cross u v)=mass n (favor u v)+mass n (favor v u) := by
  induction n generalizing u v with
  | zero =>
    cases l : u [] <;> cases r : v [] <;>
      simp [mass,words,cross,favor,List.filter_cons,l,r]
  | succ n ih =>
    have l := ih (side u false) (side v false)
    have r := ih (side u true) (side v true)
    rw [split,split,split]
    unfold side cross favor at *
    dsimp only at *
    omega

theorem both (n : Nat) {p : Nat} {f : Nat → Paint} (a : Anti f p) (i j : Nat) :
    edges (n+1) (f i) j=(labels n (f i) j).length+(labels n (f (i+p)) j).length := by
  have e : accept (f (i+p)) j=favor (axis (f i) j true) (axis (f i) j false) := by
    funext w
    unfold Anti at a
    simp [accept,favor,axis,a,Bool.and_comm]
  unfold labels
  rw [e]
  exact parts n _ _

def Rich (n : Nat) (f : Paint) (j : Nat) :=
  2^(n+1)≤8*((n+1)*(labels n f j).length)

theorem abundant (n : Nat) {p : Nat} {f : Nat → Paint} (s : Sweep f) (a : Anti f p) :
    ∃i≤2*p,∃j<n+1,Rich n (f i) j := by
  obtain ⟨i,l,h⟩ := balance n s a
  obtain ⟨j,b,g⟩ := major n (edges (n+1) (f i))
  have r := Nat.le_trans (minority _ _) g
  rw [both n a,Nat.mul_add] at r
  unfold Good at h
  by_cases z : Rich n (f i) j
  · exact ⟨i,by omega,j,b,z⟩
  refine ⟨i+p,by omega,j,b,?_⟩
  unfold Rich at z ⊢
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
