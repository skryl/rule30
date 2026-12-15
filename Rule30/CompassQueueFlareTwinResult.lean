import Rule30.CompassQueueFlareTwin

/-! Run an arbitrary program of switch letters on the computed
sum and read its stationary alarm on the same physical trajectory. -/
namespace Rule30.ForwardLoom.Switch.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

variable (w : Tape) (b c : Bool)

def Enough (w : Tape) := 4≤w.length

theorem safe (e : Enough w) (s : Nat) (l : s<20) :
    Toggle.Clear (run (east w b c) s) (due w-s) := by
  have q : Packet (run (east w b c) (20+78*w.length)) (coast w.length)
      (w.foldl act (value b c)) := by
    rw [run_add,advance]
    exact finish (sample w b c).1
  have p := q.1
  rw [show 20+78*w.length=s+(20+78*w.length-s) by omega,run_add] at p
  intro i hi
  rw [Back.past p i (by unfold Enough at e;dsimp [atSite,site,coast];omega),Toggle.plain]
  apply same
  dsimp [due,duration,coast,atSite,site]
  omega

theorem transfer (e : Enough w) : run (board w b c) 20=planted w (contact w b c) := by
  rw [board,Toggle.countdown (by unfold due;omega) (safe w b c e),advance,
    show due w-20=duration w.length by unfold due;omega];rfl

theorem dark (e : Enough w) (s : Nat) (l : s<20) : ¬lit (run (board w b c) s) := by
  rw [board,Toggle.countdown (by unfold due;omega) (fun u g => safe w b c e u (by omega))]
  exact (safe w b c e s l).dark

theorem report (e : Enough w) :
    (w.foldl act (value b c)=.first → first (board w b c) (5434*w.length+36)) ∧
    (w.foldl act (value b c)≠.first → ¬rings (board w b c)) := by
  have a := result (w:=w) (sample w b c).1
  rw [←transfer _ _ _ e] at a
  constructor
  · intro h
    rw [show 5434*w.length+36=20+(duration w.length+16) by dsimp [duration,coast];omega]
    exact first.shift (a.1 h) (dark _ _ _ e)
  rintro h ⟨s,f⟩
  by_cases l : s<20
  · exact dark _ _ _ e _ l f
  exact a.2 h ⟨s-20,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩

theorem observe (u v : List Command) (e : Enough (build (u++v))) :
    let a := build (u++v)
    let i := atSite (front (coast a.length) (build v))
    let y := run (board a b c) (20+312*u.length)
    let z := u.foldl applyTo (value b c)
    y (i+4)=decide (z=.first) ∧ y (i+2)=decide (z=.third) := by
  dsimp only
  rw [run_add,transfer _ _ _ e]
  exact Switch.observe u v (sample _ _ _).1

theorem add (v : List Command) (e : Enough (build v)) :
    let i := atSite (base (build v))
    let y := run (board (build v) b c) 20
    y (i+4)=(b && c) ∧ y (i+2)=(b ^^ c) := by
  have h := observe b c [] v e
  dsimp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil] at h
  dsimp only [base]
  rw [h.1,h.2]
  cases b <;> cases c <;> decide

theorem altered (b' c' : Bool) (n : Nat) (h : bits b' c'=bits b c ^^^ 2^n) :
    Copy.flip (board w b c) (cut w+↑n)=board w b' c' := by
  funext i
  rw [Copy.flip]
  by_cases l : i<cut w
  · rw [if_neg (by omega)]
    exact lower _ _ _ _ _ _ l
  rw [higher _ _ _ _ (by omega),higher _ _ _ _ (by omega),h,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rename_i g
    rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem firstFlip : Copy.flip (board w false c) (cut w+6)=board w true c :=
  altered _ _ _ _ _ 6 (by cases c <;> decide)

theorem secondFlip : Copy.flip (board w b false) (cut w)=board w b true := by
  simpa only [Int.natCast_zero,Int.add_zero] using
    altered w b false b true 0 (by cases b <;> decide)

end Rule30.ForwardLoom.Switch.Twin
