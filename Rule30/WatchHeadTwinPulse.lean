import Rule30.WatchHeadTwin

/-! Exact terminal responses. Every two-bit input, including 00,
gives a raw 0110. The stationary 01 excludes that false positive.
In every positive history the first generated one matters. A
separate single-cell intervention prevents any report forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Watched.Control (Gap)

def contact : Key → Nat
  | (false,false) => 104
  | (false,true) => 432
  | (true,false) => 141
  | (true,true) => 527

def stamp : Key → Nat
  | (false,false) => 2730
  | (false,true) => 9090
  | (true,false) => 11230
  | (true,true) => 14210

def rounds (p : Key) := (stamp p-20*(contact p+1))/10

private def result (p : Key) (y : Nat) :=
  active y && answer (yes p) (rounds p) (word y 13)

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem trace (p : Key) :
    inspect (contact p) (result p) (load p)=true := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem pulse (p : Key) :
    First false (start p) (20*contact p+19) ∧ outcome (start p) (yes p) (stamp p) := by
  have u := trace p
  rw [inspect_eq] at u
  obtain ⟨z,h,v,r,d⟩ := through (charged p) u false
  rw [result,Bool.and_eq_true] at v
  have a : signalAt (start p) (contact p) true := ⟨z,h,v.1,r,d⟩
  refine ⟨a.flag.2 rfl,?_⟩
  have g : Gap (start p) (20*contact p) (installed z) := ⟨r,d.1⟩
  have w : Gap (installed z) 13 (Watched.Control.build (Watched.Control.ground 13) (word z 13)) :=
    ⟨(stage h 13 (by decide)).2,fun t l => baseline h t (by omega)⟩
  rw [show stamp p=20*contact p+13+(7+10*rounds p) by
    rcases p with ⟨i,j⟩;cases i <;> cases j <;> decide]
  exact chain (g.trans w) (tail v.2)

def write (p : Key) := if p.1 then 1540 else 1580
def changed (p : Key) := flip (run (start p) (write p)) (48+↑(write p))

private def edit (i m y : Nat) := count (finish false m) 20 0 (word y 0 ^^^ 2^i)

private theorem muted {p : Key} {n m : Nat} (e : write p=20*n)
    (h : inspect n (edit (47+20*n) m) (load p)=true) :
    ¬Watched.alarm.eventually (changed p) := by
  rw [inspect_eq] at h
  obtain ⟨z,a,u,g,_⟩ := through (charged _) h false
  obtain ⟨q,v,d⟩ := last (t:=0) (m:=20) (by decide) u
  rw [changed,e,start,g,show (48:Int)+↑(20*n:Nat)=1+↑(47+20*n:Nat) by omega,
    installed,rev]
  exact mt d.eventual.mp (sealed v)

theorem suppression (p : Key) (h : yes p=true) :
    ¬Watched.alarm.eventually (changed p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  · contradiction
  · exact muted (n:=79) (m:=1441) rfl (by decide +kernel)
  · exact muted (n:=77) (m:=816) rfl (by decide +kernel)
  exact muted (n:=77) (m:=1922) rfl (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
