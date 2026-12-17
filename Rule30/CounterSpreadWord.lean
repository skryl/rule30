import Rule30.CounterSpreadLoad

/-!
The same finite input controls stored digits arbitrarily far beyond
its original width. Any pair of different messages of a common length
is separated by actual writes at every subsequent level. Their rows
cannot coincide after independently shifting space and time.
-/
namespace Rule30.CounterSpread.Load
open Carrier Clock Counter Fanout

variable {w v : List Bool} {j k n : Nat}

theorem farther (h : Tap (row w) (2^n) j) (l : w.length<n) :
    width w.length < j := by
  obtain ⟨b,r⟩ := (west w).clocks (Nat.two_pow_pos w.length)
  have q : b < j := by
    apply r.before h
    rw [←Nat.mul_two,←Nat.pow_succ]
    exact Nat.pow_dvd_pow 2 l
  exact Nat.lt_of_le_of_lt (outside r (Nat.le_refl _)) q

theorem right (w : List Bool) (s : Nat) :
    run (row w) s (width w.length+s:Int)=true ∧
      ∀ i : Int, (width w.length+s:Int)<i → run (row w) s i=false := by
  induction s with
  | zero => exact ⟨by simp [run,row],by simpa only [run,Int.natCast_zero,Int.add_zero] using east w⟩
  | succ s ih =>
    rw [run,Int.natCast_succ,←Int.add_assoc]
    refine ⟨?_,?_⟩
    · rw [step,Int.add_sub_cancel,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]; rfl
    intro i hi
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem aligned (e : w.length=v.length) (s t : Nat) (d : Int)
    (a : TrackOrigin.Match (run (row w) s) (run (row v) t) d) :
    s=t ∧ d=0 ∧ w=v := by
  have yw : Center.Edge (row w) 0 := ⟨(west w).high,(west w).blank⟩
  have yv : Center.Edge (row v) 0 := ⟨(west v).high,(west v).blank⟩
  have mw := yw.after s
  have mv := yv.after t
  have rw' := right w s
  have rv := right v t
  rw [←e] at rv
  have l : 0-(s:Int)+d=0-t := by
    by_cases b : 0-(s:Int)+d<0-t
    · have f := mw.1
      rw [a,mv.2 _ b] at f
      contradiction
    by_cases b : 0-(t:Int)-d<0-s
    · have f := mv.1
      rw [←show 0-(t:Int)-d+d=0-t by omega,←a,mw.2 _ b] at f
      contradiction
    omega
  have r : (width w.length+s:Int)+d=width w.length+t := by
    by_cases b : (width w.length+t:Int)<width w.length+s+d
    · have f := rw'.1
      rw [a,rv.2 _ b] at f
      contradiction
    by_cases b : (width w.length+s:Int)<width w.length+t-d
    · have f := rv.1
      rw [←show (width w.length+t:Int)-d+d=width w.length+t by omega,←a,rw'.2 _ b] at f
      contradiction
    omega
  have b : s=t := by omega
  have c : d=0 := by omega
  refine ⟨b,c,storedWord e s ?_⟩
  subst t d
  intro i _
  simpa only [ray,Int.add_zero] using a (i-s)

def byTime (n : Nat) := bound (2^n)*2^n

theorem time (h : Tap (row w) (2^n) j) : (j-1)*2^n ≤ byTime n :=
  Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) h.le)

theorem propagation (e : w.length=v.length) (d : w≠v) (l : w.length≤n)
    (h : Tap (row w) (2^n) j) (g : Tap (row v) (2^n) k) :
    Recurs (row w) (row v) (2^n) j k (byTime n) := by
  intro t u
  have m := Nat.le_trans (time h) u
  have q := Nat.le_trans (time g) u
  have f := outside h l
  obtain ⟨a,b,c,z⟩ := (change_iff (west w) (west v) h g (Nat.two_pow_pos n) m q).mpr
    (fun r => d (storedWord e t (fun i hi => r.2 i (by omega))))
  have p := z.gate h g (by omega) (by omega)
  exact ⟨a,b,c,p,p.switch h g (by omega) (by omega)⟩

theorem unbounded (e : w.length=v.length) (d : w≠v) (l : w.length<n) :
    ∃ j k, Tap (row w) (2^n) j ∧ Tap (row v) (2^n) k ∧
      width w.length<j ∧ width v.length<k ∧
      Recurs (row w) (row v) (2^n) j k (byTime n) := by
  obtain ⟨j,h⟩ := (west w).clocks (Nat.two_pow_pos n)
  obtain ⟨k,g⟩ := (west v).clocks (Nat.two_pow_pos n)
  exact ⟨j,k,h,g,farther h l,farther g (by omega),propagation e d (by omega) h g⟩

end Rule30.CounterSpread.Load
