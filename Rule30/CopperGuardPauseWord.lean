import Rule30.CopperGuardPauseCode

/-!
Consume a finite piece of a time-dependent stream in chronological
order. Compress the position of its unique hold whenever the
corresponding initial segment consists entirely of blank samples.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

open Triad (iterateAdd)
variable {α : Type} {m : Nat}
abbrev Drive (α : Type) := Nat → α → α
def walk (d : Drive α) (x : α) : Nat → α
  | 0 => x
  | t+1 => d t (walk d x t)

theorem add (d : Drive α) (x : α) (k t : Nat) :
    walk d x (k+t)=walk (fun u => d (k+u)) (walk d x k) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,walk,ih,walk]

theorem agree {d e : Drive α} (x : α) {n : Nat}
    (h : ∀u<n,d u=e u) : walk d x n=walk e x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,walk,h _ (by omega),ih (fun u l => h u (by omega))]

theorem constant {d : Drive α} (f : α → α) (x : α) {n : Nat}
    (h : ∀u<n,d u=f) : walk d x n=iterateSource f x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,h _ (by omega),ih (fun u l => h u (by omega)),
      iterateAdd]
    rfl

theorem pulse {d : Drive α} (f g : α → α) (x : α) {k n : Nat}
    (h : ∀u<k+1+n,d u=if u=k then g else f) :
    walk d x (k+1+n)=iterateSource f (g (iterateSource f x k)) n := by
  rw [add,walk,h k (by omega),if_pos rfl,
    constant f x (fun u l => (h u (by omega)).trans (if_neg (by omega)))]
  exact constant f _ (fun u l => (h _ (by omega)).trans (if_neg (by omega)))

theorem move (b : Bound α m) (f g : α → α) (x : α) (d : Nat → Drive α)
    {a l : Nat} (u : a+1+m≤l)
    (h : ∀i t,t<a+1+m → d i t=if t=i then g else f)
    (q : ∀t,a+1+m≤t → t<l → d a t=d (index m a) t) :
    walk (d a) x l=walk (d (index m a)) x l := by
  have k := small m a
  have z : index m a+1+(m+(a-index m a))=a+1+m := by omega
  have e : walk (d a) x (a+1+m)=walk (d (index m a)) x (a+1+m) := by
    rw [pulse f g _ (h a),balance b f g]
    exact (congrArg (walk (d (index m a)) x) z.symm).trans
      (pulse f g _ (fun t p => h _ t (by omega))) |>.symm
  obtain ⟨r,p⟩ := Nat.exists_eq_add_of_le u
  rw [p,add,add (d (index m a)),e]
  exact agree _ (fun t g => q _ (by omega) (by omega))

end Rule30.Copper.GuardPause
