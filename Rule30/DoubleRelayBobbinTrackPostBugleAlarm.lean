import Rule30.DoubleRelayBobbinTrackPostBugleEdit

/-! Exact silence and permanent activation, even when the live gate
is switched in the middle of a run. One ultimately periodic program
has a finite encoding common to both initial bits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

def alarm (f : Nat → Nat) : Plan := fun n => ⟨f n,false,true,false⟩
def steady : Plan := alarm (fun _ => 0)
def dates (p : Plan) (t : Nat) := ∃n,t=time p n+53183

variable {x : Row} {p : Plan} {v : Bool} {n m t : Nat} {f : Nat → Nat}

theorem held (f : Nat → Nat) (v : Bool) (n : Nat) : state (alarm f) v n=v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih]
    cases v <;> rfl

theorem announces (g : gate x (tape (alarm f) 0) v) (dense : Bool) (t : Nat) :
    found true dense x t ↔ v=true ∧ dates (alarm f) t := by
  rw [detect g]
  cases v <;> simp [held,fire,admits,point,dates,alarm]

theorem off (f : Nat → Nat) (dense : Bool) (t : Nat) :
    ¬ found true dense (init (alarm f) false) t := by
  rw [announces (first _ _)]
  simp

theorem on (f : Nat → Nat) (dense : Bool) (n : Nat) :
    found true dense (init (alarm f) true) (time (alarm f) n+53183) :=
  (announces (first _ _) _ _).mpr ⟨rfl,n,rfl⟩

theorem afterSwitch (f : Nat → Nat) (v : Bool) (n : Nat) (dense : Bool)
    (l : time (alarm f) n≤t) :
    Seen dense (edited (init (alarm f) v) (time (alarm f) n)) t ↔
      v=false ∧ dates (rest (alarm f) n) (t-time (alarm f) n) := by
  have h := toggle (input (alarm f) v n)
  rw [held] at h
  rw [onward _ _ l]
  exact (announces (f:=fun j => f (n+j)) h dense _).trans
    (and_congr_left fun _ => by cases v <;> decide)

theorem ignite (f : Nat → Nat) (n : Nat) (dense : Bool) (t : Nat) :
    Seen dense (edited (init (alarm f) false) (time (alarm f) n)) t ↔
      ∃m,t=time (alarm f) n+time (rest (alarm f) n) m+53183 := by
  by_cases l : t<time (alarm f) n
  · rw [kept (first _ _) _ _ l]
    exact iff_of_false (off f _ _) (by rintro ⟨m,rfl⟩;omega)
  rw [afterSwitch _ _ _ _ (by omega),dates,eq_self_iff_true,true_and]
  apply exists_congr
  intro m
  omega

theorem silence (f : Nat → Nat) (n : Nat) (dense : Bool) (t : Nat) :
    Seen dense (edited (init (alarm f) true) (time (alarm f) n)) t ↔
      t<time (alarm f) n ∧ dates (alarm f) t := by
  by_cases l : t<time (alarm f) n
  · rw [kept (first _ _) _ _ l,announces (first _ _)]
    simp [l]
  rw [afterSwitch _ _ _ _ (by omega)]
  simp [l]

theorem late (f : Nat → Nat) (n : Nat) (dense : Bool) (B : Nat) :
    ∃t>B, Seen dense (edited (init (alarm f) false) (time (alarm f) n)) t := by
  have z (p : Plan) (m : Nat) : m≤time p m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := increasing p m;omega
  refine ⟨_,?_,(ignite f n dense _).mpr ⟨B,rfl⟩⟩
  have := z (rest (alarm f) n) B
  omega

theorem steadyTime (n : Nat) : time steady n=138628*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [time,ih,Nat.mul_succ]
    rfl

theorem periodic (dense : Bool) :
    ∃E : Encoding,∀w : List Bool,∀t : Nat,
      found true dense (E.row w) t ↔ w.headD false=true ∧ ∃n,t=138628*n+53183 := by
  obtain ⟨E,h⟩ := fixed ⟨0,false,true,false⟩
  refine ⟨E,fun w t => ?_⟩
  have a : E.row w=init steady (w.headD false) := h w
  rw [a,steady,announces (f:=fun _=>0) (first _ _)]
  exact and_congr_right fun _ => exists_congr fun n => by
    change (t=time steady n+53183) ↔ _
    rw [steadyTime]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
