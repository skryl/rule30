import Rule30.DoubleRelayBobbinTrackLatchGaps

/-! If entire timestamps are absent, a measured interval can cover
arbitrarily many commands. Its low digits still record the first
head. No indices for the missing timestamps are used by the reader. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Missing
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass.Queue (data limit skip production twice)
open TrackClock (gap starts strobes)
set_option Elab.async false

def valuation (n : Nat) : Nat :=
  if n=0 ∨ n%2=1 then 0 else valuation (n/2)+1
termination_by n
decreasing_by omega

theorem odd (w m : Nat) (o : m%2=1) : valuation (2^w*m)=w := by
  induction w with
  | zero => rw [Nat.pow_zero,Nat.one_mul,valuation,if_pos (Or.inr o)]
  | succ w ih =>
    have e : 0<2^w*m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,valuation,if_neg (by omega),
      Nat.mul_div_cancel_left _ (by decide : 0<2),ih]

def rank (p : CTS.Program) := (data p).length+2-3+1+4

theorem power (p : CTS.Program) : (Rotor.Front.Pair.Compass.Queue.panel p).P=2^rank p := by
  change 2*2^((data p).length+2-3)*2^4=_
  rw [←Nat.pow_succ',←Nat.pow_add];rfl

def scale (l : Bool) := if l then 1 else 2
def base (l b : Bool) := (if b then 1 else 3)+(if l then 0 else 21 : Nat)
def dates (p : CTS.Program) (w : Word) (l : Bool) := if l then starts p w else strobes p w

theorem rising (p : CTS.Program) (w : Word) (l : Bool) (i : Nat) :
    dates p w l i<dates p w l (i+1) := by
  cases l
  · exact TrackClock.increases _ _ _
  exact TrackClock.startsLater _ _ _

theorem ordered {f : Nat → Nat} (a : ∀i,f i<f (i+1)) (i j : Nat) (b : i≤j) :
    f i≤f j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (a j))

theorem first (p : CTS.Program) (w : Word) (l : Bool) (k : Nat)
    (h : line p w k≠[]) :
    ∃m,gap (dates p w l) k=2^(rank p+3*k)*(base l (heads p w k)+16*m) := by
  let z := production p (3*k) (heads p w k)
  have a : gap (dates p w l) k=(Rotor.Front.Pair.Compass.Queue.panel p).P*(skip (3*k) (heads p w k) +
      2^(limit (3*k) (line p w k))*Rotor.Front.Pair.Compass.Queue.body z+(if l then 0 else 21)*2^(3*k)) := by
    cases l
    · exact TrackClock.launchGap h
    rw [dates,if_pos rfl,TrackClock.startsGap,Walker.true_bit p w k h,(Walker.follows p w k h).2]
    simp only [if_true,Nat.zero_mul,Nat.add_zero,z]
  have d : ∃m,2^(limit (3*k) (line p w k))*Rotor.Front.Pair.Compass.Queue.body z=2^(3*k)*(16*m) := by
    have n := List.length_pos_iff.mpr h
    obtain ⟨u,e⟩ := Nat.pow_dvd_pow 2
      (show 3*k+3≤limit (3*k) (line p w k) by unfold limit;omega)
    refine ⟨u*(Rotor.Front.Pair.Compass.Queue.body z/2),?_⟩
    rw [e,Nat.pow_add]
    conv => lhs;rw [←twice z]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm u 2,←Nat.mul_assoc (2^3) 2]
  obtain ⟨m,e⟩ := d
  refine ⟨m,?_⟩
  have s : skip (3*k) (heads p w k)=2^(3*k)*(if heads p w k then 1 else 3) := by
    cases heads p w k <;> simp only [skip,if_true,if_false,Bool.false_eq_true,Nat.pow_succ] <;> omega
  rw [a,e,s,power,Nat.pow_add,Nat.mul_assoc,base,Nat.mul_comm (if l then 0 else 21) (2^(3*k)),
      ←Nat.mul_add,←Nat.mul_add]
  rw [Nat.add_right_comm _ (16*m)]

theorem merged (p : CTS.Program) (w : Word) (l : Bool) (k t : Nat)
    (a : k<t) (ongoing : ∀i,line p w i≠[]) :
    ∃m,dates p w l t-dates p w l k=
      2^(rank p+3*k)*(base l (heads p w k)+(8*scale l)*m) := by
  induction t with
  | zero => omega
  | succ t ih =>
    obtain ⟨m,d⟩ := first p w l t (ongoing t)
    by_cases b : k=t
    · subst k
      cases l
      · exact ⟨m,d⟩
      refine ⟨2*m,?_⟩
      rw [←gap,d]
      congr 2
      change 16*m=8*(2*m)
      omega
    have h : k<t := by omega
    obtain ⟨n,e⟩ := ih h
    have v : 2^(rank p+3*k)*(8*scale l) ∣ gap (dates p w l) t := by
      have y : scale l ∣ base l (heads p w t)+16*m := by
        cases l <;> cases heads p w t <;> simp [scale,base] <;> omega
      rw [d,←Nat.mul_assoc]
      exact Nat.mul_dvd_mul (by
        rw [show (8:Nat)=2^3 by decide,←Nat.pow_add]
        exact Nat.pow_dvd_pow _ (by omega)) y
    obtain ⟨r,u⟩ := v
    have p1 := ordered (rising p w l) k t (by omega)
    have p2 := rising p w l t
    refine ⟨n+r,?_⟩
    rw [show dates p w l (t+1)-dates p w l k=
      dates p w l t-dates p w l k+gap (dates p w l) t by unfold gap;omega,e,u]
    rw [Nat.mul_assoc _ (8*scale l) r,←Nat.mul_add,Nat.add_assoc,Nat.mul_add (8*scale l)]

theorem launch (p : CTS.Program) (w : Word) (k t : Nat)
    (l : k<t) (ongoing : ∀i,line p w i≠[]) :
    ∃m,starts p w t-starts p w k=
      2^(rank p+3*k)*((if heads p w k then 1 else 3)+8*m) :=
  merged p w true k t l ongoing

end Rule30.DoubleRelay.Bobbin.Track.Latch.Missing
