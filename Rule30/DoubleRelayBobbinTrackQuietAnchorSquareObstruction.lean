import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareLinear

/-! Two independent clock translations force many genuinely
nonlinear squares. If all slices looked affine, the dominant
residual on a fixed half would repeat before the anti-period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
set_option Elab.async false


def Second (f : Nat → Paint) (d : Nat) :=
  ∀i w,f i (false::true::w)=f (i+d) (false::false::w)

variable {p d n : Nat} {f : Nat → Paint}

theorem constantTilt (s : Sweep f) (h : ∀i≤p,Narrow n (f i)) {j : Nat} (l : j<n+1)
    (i : Nat) (b : i≤p) : tilt (n+1) (slope (f i) j)=tilt (n+1) (slope (f 0) j) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u := stay (t:=false) (narrow (h i (by omega)) l) (narrow (h (i+1) b) l)
      (fun w => by rw [Bool.xor_false];exact congrFun (slopeSweep s j i) w)
    rw [Bool.xor_false] at u
    exact u.symm.trans (ih (by omega))

private theorem twice {y : Nat → Bool} {c : Bool} (e : 2*d ∣ p)
    (h : ∀i,i+d≤p → y i=(y (i+d) ^^ c)) : y p=y 0 := by
  have q (m : Nat) (b : 2*d*m≤p) : y (2*d*m)=y 0 := by
    induction m with
    | zero => rw [Nat.mul_zero]
    | succ m ih =>
      rw [Nat.mul_succ] at b ⊢
      rw [show 2*d*m+2*d=2*d*m+d+d by omega,←ih (by omega)]
      have r := h (2*d*m) (by omega)
      rw [h (2*d*m+d) (by omega)] at r
      rw [r]
      exact (show ∀a c : Bool,a=((a ^^ c) ^^ c) by decide) _ _
  obtain ⟨k,g⟩ := e
  exact g.symm ▸ q k (by omega)

theorem obstruction (s : Sweep f) (t : Second f d) (a : Anti f p) (e : 2*d ∣ p)
    (h : ∀i≤p,Narrow n (f i)) : False := by
  let u := fun j => tilt (n+1) (slope (f 0) j)
  let y := fun i => tilt (n+1) (residual (f i) u)
  have clear (i : Nat) (v : i≤p) : clearAt (n+1) (residual (f i) u) :=
    flat (h i v) (fun _ l => constantTilt s h l i v)
  have chain (i : Nat) (v : i+d≤p) : y i=(y (i+d) ^^ u 0) := by
    apply stay (clear i (by omega)) (clear (i+d) v)
    intro w
    simp only [residual,cross,side,linear,Bool.false_and,Bool.true_and,Bool.false_xor]
    rw [t i w]
    exact (show ∀b c z : Bool,(b ^^ (c ^^ z))=((b ^^ z) ^^ c) by decide) _ _ _
  have shut : y p= !y 0 := by
    apply reverse (clear 0 (by omega))
    intro w
    have g : f p (false::w)= !f 0 (false::w) := by simpa using a 0 (false::w)
    simp only [residual,cross,side,g]
    exact (show ∀b z : Bool,((!b) ^^ z)= !(b ^^ z) by decide) _ _
  have v := twice e chain
  rw [v] at shut
  cases q : y 0 <;> rw [q] at shut <;> contradiction

theorem conflict (n : Nat) (s : Sweep f) (t : Second f d) (a : Anti f p) (e : 2*d ∣ p) :
    ∃i≤p,∃j<n+1,∃k<n+1,2^(n+1)≤4*((n+1)*((n+1)*edges (n+1) (slope (f i) j) k)) := by
  by_cases h : ∃i≤p,∃j<n+1,∃k<n+1,
      2^(n+1)≤4*((n+1)*((n+1)*edges (n+1) (slope (f i) j) k))
  · exact h
  exfalso
  apply obstruction (n:=n) s t a e
  intro i b j l
  obtain ⟨k,r,v⟩ := major n (edges (n+1) (slope (f i) j))
  have g := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (n+1)
    (Nat.le_trans (minority _ _) v))
  exact Nat.lt_of_not_ge fun z => h ⟨i,b,j,l,k,r,Nat.le_trans z g⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
