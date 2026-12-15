import Rule30.CompassQueueFlareCascade

/-! Run an arbitrary program of switch letters on the computed
state and read its stationary alarm on the same physical trajectory. -/
namespace Rule30.ForwardLoom.Switch.Cascade
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

variable (w : Tape) (a b c : Bool)

def Enough (w : Tape) := 5≤w.length

theorem safe (e : Enough w) (s : Nat) (l : s<22) :
    Toggle.Clear (run (east w a b c) s) (due w-s) := by
  have q : Packet (run (east w a b c) (22+78*w.length)) (coast w.length)
      (w.foldl act (value a b c)) := by
    rw [run_add,advance]
    exact finish (sample w a b c).1
  have p := q.1
  rw [show 22+78*w.length=s+(22+78*w.length-s) by omega,run_add] at p
  intro i hi
  rw [Back.past p i (by unfold Enough at e;dsimp [atSite,site,coast];omega),Toggle.plain]
  apply same
  dsimp [due,duration,coast,atSite,site]
  omega

theorem transfer (e : Enough w) : run (board w a b c) 22=planted w (contact w a b c) := by
  rw [board,Toggle.countdown (by unfold due;omega) (safe w a b c e),advance,
    show due w-22=duration w.length by unfold due;omega];rfl

theorem dark (e : Enough w) (s : Nat) (l : s<22) : ¬lit (run (board w a b c) s) := by
  rw [board,Toggle.countdown (by unfold due;omega) (fun u g => safe w a b c e u (by omega))]
  exact (safe w a b c e s l).dark

theorem report (e : Enough w) :
    (w.foldl act (value a b c)=.first → first (board w a b c) (5434*w.length+38)) ∧
    (w.foldl act (value a b c)≠.first → ¬rings (board w a b c)) := by
  have r := result (w:=w) (sample w a b c).1
  rw [←transfer _ _ _ _ e] at r
  constructor
  · intro h
    rw [show 5434*w.length+38=22+(duration w.length+16) by dsimp [duration,coast];omega]
    exact first.shift (r.1 h) (dark _ _ _ _ e)
  rintro h ⟨s,f⟩
  by_cases l : s<22
  · exact dark _ _ _ _ e _ l f
  exact r.2 h ⟨s-22,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩

theorem observe (u v : List Command) (e : Enough (build (u++v))) :
    let w := build (u++v)
    let i := atSite (front (coast w.length) (build v))
    let y := run (board w a b c) (22+312*u.length)
    let z := u.foldl applyTo (value a b c)
    y (i+4)=decide (z=.first) ∧ y (i+2)=decide (z=.third) := by
  dsimp only
  rw [run_add,transfer _ _ _ _ e]
  exact Switch.observe u v (sample _ _ _ _).1

theorem read (v : List Command) (e : Enough (build v)) :
    let i := atSite (base (build v))
    let y := run (board (build v) a b c) 22
    y (i+4)=(!(a || b || c)) ∧ y (i+2)=(b || c) := by
  have h := observe a b c [] v e
  dsimp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil] at h
  dsimp only [base]
  rw [h.1,h.2]
  cases a <;> cases b <;> cases c <;> decide

theorem altered (a' b' c' : Bool) (n : Nat) (h : bits a' b' c'=bits a b c ^^^ 2^n) :
    Copy.flip (board w a b c) (cut w+↑n)=board w a' b' c' := by
  funext i
  rw [Copy.flip]
  by_cases l : i<cut w
  · rw [if_neg (by omega)]
    exact lower _ _ _ _ _ _ _ _ l
  rw [higher _ _ _ _ _ (by omega),higher _ _ _ _ _ (by omega),h,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rename_i g
    rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem firstFlip :
    Copy.flip (board w false b c) (cut w+11)=board w true b c :=
  altered _ _ _ _ _ _ _ 11 (by cases b <;> cases c <;> decide)

theorem secondFlip :
    Copy.flip (board w a false c) (cut w+5)=board w a true c :=
  altered _ _ _ _ _ _ _ 5 (by cases a <;> cases c <;> decide)

theorem thirdFlip : Copy.flip (board w a b false) (cut w)=board w a b true := by
  simpa only [Int.natCast_zero,Int.add_zero] using
    altered w a b false a b true 0 (by cases a <;> cases b <;> decide)

end Rule30.ForwardLoom.Switch.Cascade
