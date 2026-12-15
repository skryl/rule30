import Rule30.TwoSixValveLearnCycle

/-!
A fresh bank of occurrence dividers replaces the previous
word matcher. The preceding tap also times each warm-up by a
fresh return. The arrival dates stay exactly the same.
-/
namespace Rule30.Two.Six.Valve.Learn
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)
open Track (Port Line Valid Sound First)

structure Cursor where
  width : Nat
  sites : Nat → Int
  now : Nat

def project (u : Line) : Cursor := ⟨u.width,u.sites,u.now⟩

def Cursor.prev (u : Cursor) := if u.width=0 then 14 else u.sites (u.width-1)

def clock (x : Tape) (w a k : Nat) := if w=0 then true else ring x (w-1) a k

def waitFor (x : Tape) (w a t : Nat) :=
  if w=0 then true else decide (a<t) && clock x (w-1) a (t-a)

def Schedule (x : Tape) (z : Cursor) (w a lag t : Nat) :=
  ∃ b, First (waitFor x w a) a b ∧
    let d := max (a+lag+3) (max z.now b)+((14-z.prev).toNat+2)
    First (waitFor x w d) d t

variable {s : Board} {u : Port} {z : Line} {x y : Tape} {w a k i t b lag : Nat}

theorem clock_exact (h : Calibrated s) (w a k : Nat) :
    clock (Pipe.live s (s.tap (w-1))) w a k=true ↔ 2^w ∣ k := by
  cases w with
  | zero => exact ⟨fun _ => Nat.one_dvd _,fun _ => rfl⟩
  | succ i =>
    rw [clock,if_neg (by omega),Nat.add_sub_cancel]
    exact exact_clock (Track.antiperiod h i) _ _

theorem scanner (h : Sound s z) (t : Nat) :
    clock (Pipe.live s z.prev) z.width z.now t=Track.ring s z t := by
  apply Bool.eq_iff_iff.mpr
  rw [h.period]
  by_cases l : z.width=0
  · simp [l,clock]
  rw [Track.Line.prev,if_neg l,h.sites _ (by omega),clock_exact h.good]

theorem clock_local (e : ∀ t, a≤t → t≤a+k → x t=y t) (w : Nat) :
    clock x w a k=clock y w a k := by
  have f (j : Nat) (l : j≤k) : watch (same x a) (w-1) j=watch (same y a) (w-1) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [watch,watch,ih (by omega),same,same,e a (by omega) (by omega),e _ (by omega) (by omega)]
  rw [clock,clock,ring,ring,f _ (Nat.le_refl _)]

theorem wait_local (e : ∀ k, a≤k → k≤t → x k=y k) (w : Nat) (l : a≤t) :
    waitFor x w a t=waitFor y w a t := by
  rw [waitFor,waitFor,clock_local (a:=a) (k:=t-a) (fun k u v => e _ u (by omega))]

theorem warm (h : Valid s u) (a : Nat) :
    First (waitFor (Pipe.live s (s.tap (u.width-2))) u.width a) a (a+u.ref.length) := by
  by_cases x : u.width=0
  · have y : u.ref=[] := by rw [h.2,x];rfl
    exact ⟨Nat.le_add_right _ _,by rw [waitFor,if_pos x],fun _ p q => by rw [y,List.length_nil] at q;omega⟩
  have e : u.ref.length=2^(u.width-1) := h.size (by omega)
  have f (t : Nat) :
      waitFor (Pipe.live s (s.tap (u.width-2))) u.width a t=true ↔
        a<t ∧ 2^(u.width-1) ∣ t-a := by
    rw [waitFor,if_neg x,Bool.and_eq_true,decide_eq_true_eq,
      show u.width-2=u.width-1-1 by omega,clock_exact h.1]
  have y := Nat.two_pow_pos (u.width-1)
  refine ⟨Nat.le_add_right _ _,(f _).mpr ⟨by omega,by rw [Nat.add_sub_cancel_left,e];exact Nat.dvd_refl _⟩,?_⟩
  intro t p q
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨m,d⟩ := (f t).mp g
  have := Nat.le_of_dvd (by omega) d
  omega

theorem scheduled (h : Valid s u) (z : Line) (lag : Nat) :
    Schedule (Pipe.live s (s.tap (u.width-2))) (project z) u.width u.now lag (Track.launch u z lag) :=
  ⟨_,warm h _,warm h _⟩

theorem Schedule.unique {z : Cursor} (e : Schedule x z w a lag t) (f : Schedule x z w a lag b) : t=b := by
  obtain ⟨_,l,v⟩ := e
  obtain ⟨_,q,r⟩ := f
  rw [l.unique q] at v
  exact v.unique r

theorem transfer (h : First (waitFor x w a) a b)
    (e : ∀ k, a≤k → k≤b → y k=x k) : First (waitFor y w a) a b := by
  refine ⟨h.1,(wait_local e w h.1).trans h.2.1,?_⟩
  intro k l d
  rw [wait_local (x:=y) (y:=x) (fun j t g => e _ t (by omega)) w l]
  exact h.2.2 _ l d

theorem schedule_local (h : Valid s u)
    (e : ∀ k, u.now≤k → k≤Track.launch u z lag → x k=Pipe.live s (s.tap (u.width-2)) k) :
    Schedule x (project z) u.width u.now lag (Track.launch u z lag) := by
  refine ⟨_,transfer (warm h u.now) (fun _ y l => e _ y (by unfold Track.launch;omega)),?_⟩
  exact transfer (warm h _) (fun _ y l => e _ (by simp only [project] at *;omega) l)

end Rule30.Two.Six.Valve.Learn
