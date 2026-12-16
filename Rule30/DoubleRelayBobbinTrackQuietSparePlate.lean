import Rule30.DoubleRelayBobbinTrackQuietSpareContact

/-! The inverse plate is calculated once with the dummy suffix 1000...
and has no data bit or trigger as an argument. The OR guard means
that every admissible delay and bit uses precisely this same west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Solo
set_option Elab.async false

variable (m n : Nat)

def entry := Gate.entry (duration m) n
def port := Gate.port (duration m) n
def dummy : Row := fun i => decide (i=entry m n)
def plate := Gate.stage (duration m) n (dummy m n)
def mount (x : Row) : Row := fun i => if i<entry m n then plate m n i else x i

theorem east (x : Row) (s : Nat) (i : Int) (l : entry m n+↑s≤i) :
    run (mount m n x) s i=run x s i :=
  light_cone (fun j g _ => if_neg (by omega))

theorem pin (s : Nat) (i : Int) (l : 0≤i) :
    atRay (plate m n) (entry m n) s i=decide (i=0) := by
  rw [atRay,plate,Gate.rays _ _ _ _ _ (by unfold entry;omega)]
  change atRay (dummy m n) (entry m n) s i=_
  induction s generalizing i with
  | zero => simp [atRay,run,dummy];omega
  | succ s ih =>
    rw [next,ih _ l,ih _ (by omega),ih _ (by omega),
      decide_eq_false (show i+1≠0 by omega),decide_eq_false (show i+2≠0 by omega)]
    simp [localRule]

theorem guard (s : Nat) (l : s≤duration m) :
    atRay (plate m n) (entry m n) s (-1)=decide (s%2=1) := by
  have e := (Gate.ready (duration m) n (dummy m n)).patch 31 (by decide)
  have z : atRay (plate m n) (entry m n) (duration m) (-1)=false := by
    rw [atRay,show entry m n+↑(duration m)+ -1=Gate.port (duration m) n-32+↑(31:Nat) by
      unfold entry Gate.entry;omega,plate,←e]
    decide
  have a (j : Nat) : ∀u : Nat,u+j=duration m →
      atRay (plate m n) (entry m n) u (-1)=decide (u%2=1) := by
    induction j with
    | zero =>
      intro u h
      rw [Nat.add_zero] at h
      rw [h,z,decide_eq_false (by unfold duration;omega)]
    | succ j ih =>
      intro u h
      have g := ih (u+1) (by omega)
      rw [next,pin _ _ _ (-1+1) (by decide),show decide ((-1:Int)+1=0)=true by decide] at g
      simp only [localRule,Bool.true_or,Bool.xor_true] at g
      have d : decide ((u+1)%2=1)= !decide (u%2=1) := by
        by_cases p : u%2=1 <;> simp [p] <;> omega
      rw [d] at g
      exact Bool.not_inj g
  exact a (duration m-s) s (by omega)

def Shield (x : Row) := ∀s<duration m,
  (atRay x (entry m n) s 0 || atRay x (entry m n) s 1)=true ∧
  (s%2=0 → atRay x (entry m n) s 0=true)

variable {m n : Nat} {x : Row}

theorem Shield.west (h : Shield m n x) (s : Nat) (l : s≤duration m) (i : Int) (lt : i<0) :
    atRay (mount m n x) (entry m n) s i=atRay (plate m n) (entry m n) s i := by
  induction s generalizing i with
  | zero => rw [atRay,atRay,run,run,mount,if_pos (by omega)]
  | succ s ih =>
    have t (j : Int) (u : 0≤j) : atRay (mount m n x) (entry m n) s j=
        atRay x (entry m n) s j := east _ _ _ _ _ (by omega)
    have d := h s (by omega)
    have w := guard m n s (by omega)
    rw [next,next (x:=plate m n),ih (by omega) i lt]
    rcases (show i= -1 ∨ i= -2 ∨ i< -2 by omega) with rfl|rfl|v
    · rw [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
        t _ (by decide),t _ (by decide),localRule,localRule,d.1,pin _ _ _ 0 (by decide)]
      simp
    · rw [show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
        ih (by omega) _ (by decide),w,t _ (by decide),pin _ _ _ 0 (by decide)]
      by_cases g : s%2=0
      · rw [d.2 g];rfl
      rw [decide_eq_true (show s%2=1 by omega)]
      simp [localRule]
    rw [ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem Shield.same (h : Shield m n x) :
    mount m n x=Gate.stage (duration m) n x := by
  have u : run (mount m n x) (duration m)=run (Gate.stage (duration m) n x) (duration m) := by
    funext i
    by_cases l : i<port m n
    · have a := h.west (duration m) (Nat.le_refl _) (i-port m n) (by omega)
      rw [atRay,atRay,show entry m n+↑(duration m)+(i-port m n)=i by
        unfold entry port Gate.entry;omega] at a
      unfold port at l
      rw [a,plate,Gate.restore,Gate.restore,Gate.dock,Gate.dock,if_pos l,if_pos l]
    rw [east _ _ _ _ _ (by unfold entry Gate.entry;unfold port at l;omega),
      Gate.rays _ _ _ _ _ (by unfold Gate.entry;unfold port at l;omega)]
  apply Classical.byContradiction
  intro ne
  apply run_ne_of_bounded (r:=entry m n) ne _ _ u
  intro i g
  rw [mount,if_neg (by omega),Gate.upper _ _ _ _ (by unfold entry at g;omega)]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
