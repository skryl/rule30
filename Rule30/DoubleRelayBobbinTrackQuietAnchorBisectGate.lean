import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectPhase

/-! Only the chosen phase and its antipode need to be checked
for an abundant class of complete squares. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square
open TrackReturn (bisect finds)
set_option Elab.async false

def good (n : Nat) (h : Paint) := (gates n).any (accept n h)
def adjust (n p : Nat) (f : Nat → Paint) (i : Nat) :=
  if good n (f i) then i else i+p
def fast (n d q r p : Nat) (f : Nat → Paint) :=
  adjust n p f (whereAt n d q r f)

private theorem enabled {n j k : Nat} {h : Paint} {a b : Bool}
    (l : j<n+1) (u : k<n+1)
    (x : 2^(n+1)≤4*((n+1)*((n+1)*(8*(labels n h j k a b).length)))) :
    good n h=true := by
  apply List.any_eq_true.mpr
  refine ⟨⟨j,k,a,b⟩,(scope n _).mpr ⟨Nat.le_of_lt_succ l,Nat.le_of_lt_succ u⟩,
    decide_eq_true ?_⟩
  rw [show 32=4*8 by decide]
  dsimp only
  exact Nat.le_trans x (Nat.le_of_eq (by ac_rfl))

variable {p n d q r : Nat} {f : Nat → Paint}

theorem candidate {i : Nat} (a : Anti f p) (z : ¬Narrow n (f i)) :
    good n (f i)=true ∨ good n (f (i+p))=true := by
  by_cases s : good n (f i)=true ∨ good n (f (i+p))=true
  · exact s
  exfalso
  apply z
  intro j l
  obtain ⟨k,u,b⟩ := major n (edges (n+1) (slope (f i) j))
  let t : Nat → Paint := fun o => if o%2=0 then f i else f (i+p)
  have g : Anti t 1 := by
    intro o w
    by_cases v : o%2=0
    · rw [show t (o+1)=f (i+p) by simp [t,show (o+1)%2≠0 by omega],
        show t o=f i by simp [t,v],a]
    rw [show t (o+1)=f i by simp [t,show (o+1)%2=0 by omega],
      show t o=f (i+p) by simp [t,v],a,Bool.not_not]
  obtain ⟨o,c,v,w,h⟩ := popular g 0 j k n
  have e := Nat.le_trans (minority _ _) b
  have th : few (n+1) (slope (f i) j)≤
       (n+1)*(8*(labels n (t o) j k v w).length) :=
    Nat.le_trans e (Nat.mul_le_mul_left _ h)
  apply Nat.lt_of_not_ge
  intro y
  have win := enabled (h:=t o) (a:=v) (b:=w) l u
    (Nat.le_trans y (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ th)))
  rcases show o=0 ∨ o=1 by omega with rfl|rfl
  · exact s (.inl win)
  exact s (.inr win)

theorem found (n : Nat) (s : Sweep f) (t : Second f d) (a : Anti f p)
    (e : p=2*d*2^q) (b : p≤2^r) :
    let i := fast n d q r p f
    i≤2*p ∧ good n (f i)=true := by
  obtain ⟨l,z⟩ := broken n s t a e b
  have w := candidate a z
  unfold fast adjust
  split
  · exact ⟨by omega,by assumption⟩
  next h => exact ⟨by omega,w.resolve_left h⟩

theorem fits {n : Nat} {v : Paint} (h : good n v=true) :
    let g := gate n v
    g.j≤n ∧ g.k≤n ∧
      2^(n+1)≤32*((n+1)*((n+1)*(labels n v g.j g.k g.a g.b).length)) := by
  have p : ((gates n).find? (accept n v)).isSome :=
    List.find?_isSome.mpr (List.any_eq_true.mp h)
  obtain ⟨d,q⟩ := Option.isSome_iff_exists.mp p
  have fit := (scope n d).mp (List.mem_of_find?_eq_some q)
  have ok := List.find?_some q
  have z : gate n v=d := by rw [gate,q];rfl
  dsimp only
  rw [z]
  exact ⟨fit.1,fit.2,of_decide_eq_true ok⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
