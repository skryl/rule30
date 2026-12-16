import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectTest

/-! Two bisections, no monotonicity assumption. The first locates
a change in the dominant residual over a double translation.
The second locates a failure next to a passing phase. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square
open TrackReturn (bisect finds)
set_option Elab.async false

def pulse (n d : Nat) (f : Nat → Paint) (i : Nat) :=
  signal n f (2*d*i) ^^ signal n f 0
def start (n d q : Nat) (f : Nat → Paint) := 2*d*bisect (pulse n d f) q 0

def index (n d : Nat) (f : Nat → Paint) (j : Nat) :=
  if verify n f j then
    if verify n f (j+d) then j+d+d else j+d
  else j

def gap (n : Nat) (f : Nat → Paint) (u i : Nat) := !verify n f (min i u)
def whereAt (n d q r : Nat) (f : Nat → Paint) :=
  if verify n f 0 then
    let j := start n d q f
    bisect (gap n f (index n d f j)) r 0+1
  else 0

variable {n d q p r : Nat} {f : Nat → Paint}

theorem begin (a : Anti f p) (e : p=2*d*2^q) (x : verify n f 0=true) :
    let j := start n d q f
    j+d+d≤p ∧ signal n f j≠signal n f (j+d+d) := by
  have b : pulse n d f 0=false := by simp [pulse]
  have c : pulse n d f (0+2^q)=true := by
    rw [pulse,Nat.zero_add,←e,last a x]
    cases signal n f 0 <;> rfl
  obtain ⟨_,u,l,v⟩ := finds _ q 0 b c
  rw [Nat.zero_add] at u
  have h := Nat.mul_le_mul_left (2*d) u
  rw [Nat.mul_succ] at h
  rw [pulse] at l
  rw [pulse,Nat.mul_succ] at v
  unfold start
  refine ⟨by omega,?_⟩
  intro g
  rw [show ∀m,m+2*d=m+d+d by intro m;omega] at v
  rw [g,v] at l
  contradiction

theorem miss {i : Nat} (s : Second f d) (z : signal n f i≠signal n f (i+d+d)) :
    index n d f i≤i+d+d ∧ verify n f (index n d f i)=false := by
  unfold index
  cases x : verify n f i
  · exact ⟨show i≤i+d+d by omega,x⟩
  cases y : verify n f (i+d)
  · exact ⟨show i+d≤i+d+d by omega,y⟩
  exact ⟨Nat.le_refl _,Bool.eq_false_iff.mpr (fun w => z (twice s x y w))⟩

theorem bracket {u : Nat} (x : verify n f 0=true) (y : verify n f u=false) (h : u≤2^r) :
    let j := bisect (gap n f u) r 0
    j+1≤u ∧ verify n f j=true ∧ verify n f (j+1)=false := by
  have b : gap n f u 0=false := by simp [gap,x]
  have c : gap n f u (0+2^r)=true := by simp [gap,Nat.min_eq_right h,y]
  obtain ⟨_,_,l,v⟩ := finds _ r 0 b c
  rw [gap,Bool.not_eq_false'] at l
  rw [gap,Bool.not_eq_true'] at v
  let j := bisect (gap n f u) r 0
  have t : j<u := by
    by_cases h : u≤j
    · rw [Nat.min_eq_right h,y] at l
      contradiction
    omega
  exact ⟨t,by rwa [Nat.min_eq_left (Nat.le_of_lt t)] at l,by rwa [Nat.min_eq_left t] at v⟩

theorem broken (n : Nat) (s : Sweep f) (t : Second f d) (a : Anti f p)
    (e : p=2*d*2^q) (b : p≤2^r) :
    let i := whereAt n d q r f
    i≤p ∧ ¬Narrow n (f i) := by
  cases z : verify n f 0
  · rw [whereAt,z]
    exact ⟨Nat.zero_le _,fun h => Bool.false_ne_true (z.symm.trans (beginAt.mpr h))⟩
  obtain ⟨g,v⟩ := begin a e z
  obtain ⟨u,h⟩ := miss t v
  obtain ⟨j,l,k⟩ := bracket z h (Nat.le_trans u (Nat.le_trans g b))
  rw [whereAt,z]
  exact ⟨Nat.le_trans j (Nat.le_trans u g),next s l k⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
