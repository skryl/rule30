import Rule30.FlareTidepoolDisplay

/-! Transfer any finite sequence of eastern toggles to one physical
station. The delays are relative and may be zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y z : Row} {a i j : Int} {t u n m k v : Nat}

structure Edit where
  wait : Nat
  site : Int
  flip : Bool

namespace Edit

def elapsed : List Edit → Nat
  | [] => 0
  | e::s => e.wait+elapsed s

def final (h : Int) : List Edit → Row → Row
  | [], x => x
  | e::s, x => final h s (Echo.switch x e.wait (e.site+h) e.flip)

def movie (h : Int) : List Edit → Row → Nat → Bool
  | [], x, n => run x n 2
  | e::s, x, n =>
    if n<e.wait then run x n 2 else
      movie h s (Echo.switch x e.wait (e.site+h) e.flip) (n-e.wait)

def Remote (s : List Edit) := ∀e∈s,19≤e.site

theorem applied (g : Stage x t u y z) (s : List Edit) (h : Remote s)
    (l : u+elapsed s≤t) :
    Stage x t (u+elapsed s) (final 0 s y) (final (Pin.shift t 6) s z) := by
  induction s generalizing u y z with
  | nil => exact g
  | cons e s ih =>
    rw [elapsed] at l
    rw [elapsed,←Nat.add_assoc,final,final,Int.add_zero]
    exact ih (g.switch e.wait (by omega) (h e (by simp)) e.flip)
      (fun f q => h f (by simp [q])) (by omega)

theorem through (g : Stage x t u y z) (s : List Edit) (h : Remote s)
    (l : u+elapsed s≤t) :
    display x t (u+elapsed s) (final (Pin.shift t 6) s z)=
      fun n => if n<u then run (install t x) n 2
        else movie (Pin.shift t 6) s z (n-u) := by
  induction s generalizing u y z with
  | nil => funext n;rw [display,elapsed,Nat.add_zero,final,movie]
  | cons e s ih =>
    rw [elapsed] at l
    rw [elapsed,←Nat.add_assoc,final,ih (g.switch e.wait (by omega) (h e (by simp)) e.flip)
      (fun f q => h f (by simp [q])) (by omega)]
    funext n
    by_cases d : n<u
    · rw [if_pos d,if_pos (by omega)]
    rw [if_neg d,movie]
    by_cases r : n<u+e.wait
    · rw [if_pos r,if_pos (by omega),g.quiet (by omega),Nat.add_sub_of_le (by omega)]
    rw [if_neg r,if_neg (by omega),Nat.sub_sub]

theorem report (x : Row) (p : Opens t) (s : List Edit) (h : Remote s)
    (l : elapsed s≤t) :
    Pin.Passage.Verdict (movie (Pin.shift t 6) s (install t x))
      (run (final 0 s (input x)) (t-elapsed s) 6) (Pin.due t) := by
  have g := stage x p
  have f := (applied g s h (by omega)).report
  rw [through g s h (by omega)] at f
  simpa using f

theorem unedited (x : Row) (s : List Edit) (h : Int) (e : ∀f∈s,f.flip=false) :
    movie h s x=fun n => run x n 2 := by
  induction s generalizing x with
  | nil => funext n;rw [movie]
  | cons f s ih =>
    funext n
    rw [movie,e f (by simp)]
    split
    · rfl
    rw [ih _ (fun r p => e r (by simp [p])),Echo.switch,if_neg (by decide)]
    change run (run x f.wait) (n-f.wait) 2=run x n 2
    rw [←run_add,Nat.add_sub_of_le (by omega)]

end Edit
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
