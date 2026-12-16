import Rule30.PentaSpliceSignalFork

/-! A physical toggle on the generated command changes the next
three-way pulse and supplies a complete stationary verdict. The
preimage is only a witness for the movie including its prefix. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
open Rotor.Front.Pair.Compass.Queue.Flare
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Bell (focus translate)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k : Nat}

def changed (u : Source) (d : Bool) (i : Nat) := !(bit u i || u.tape.stateAt d i)
def witness (u : Source) (d : Bool) (i : Nat) :=
  Pin.Passage.witness (row u d) (195*i+13) (spot u i-4)
def movie (u : Source) (d : Bool) (i : Nat) :=
  Pin.Passage.movie (row u d) (195*i+13) (spot u i-4)

theorem aligned (h : u.Clear d i) (l : i<2*u.r) :
    set (focus (run (row u d) (195*i)) (spot u i)) (changed u d i)=
      focus (run (witness u d i) (195*i+13)) (spot u i-3) := by
  funext j
  simp only [identify]
  rw [edit,translate,←run_add,focus,witness,Pin.Passage.splice,veto]
  by_cases q : j= -1
  · rw [if_pos (by omega),if_pos (by omega),show j+(spot u i-3)=spot u i-4 by omega,
      (trace h l).2.2.1]
    rfl
  rw [if_neg (by omega),if_neg (by omega),show j-3+spot u i=j+(spot u i-3) by omega]

theorem place (x : Row) (u : Source) (i : Nat) :
    Recurrent.frame (Recurrent.frame (focus (run x (195*i+13)) (spot u i-3)) 4) 10=
      focus (run x (195*(i+1))) (spot u (i+1)) := by
  funext j
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,translate,←run_add,focus]
  congr 1
  unfold spot
  omega

theorem reset (h : u.Clear d i) (l : i<2*u.r) :
    Bench (run (witness u d i) (195*(i+1))) u (i+1)
      (rerun u d i (changed u d i) (i+1)) := by
  have r := reached u d i (Nat.le_of_lt l)
  rw [clear h] at r
  have g := override (prepared r l) (changed u d i)
  rw [aligned h l,place] at g
  rw [setNow h]
  exact g

theorem resume (h : u.Clear d i) (l : i<k) (g : k≤2*u.r) :
    Bench (run (witness u d i) (195*k)) u k (rerun u d i (changed u d i) k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst k;exact reset h g
    rw [Nat.mul_succ,run_add,later (by omega : i<k)]
    exact Signal.later (ih (by omega) (by omega)) g

theorem delivery (h : u.Clear d i) (l : i<2*u.r) :
    Pin.Port (run (witness u d i) (delay u)) (port u) ∧
    run (witness u d i) (delay u) (port u)=tally u d i (changed u d i) (2*u.r) := by
  rw [←done]
  exact sendFrom (resume h l (Nat.le_refl _))

theorem receive (h : u.Clear d i) (l : i<2*u.r) :
    Pin.Passage.Verdict (movie u d i) (tally u d i (changed u d i) (2*u.r)) (due u) := by
  obtain ⟨p,q⟩ := delivery h l
  have e : movie u d i=fun t => run (witness u d i) t 2 := by
    funext t
    rw [movie,Pin.Passage.movie]
    split
    · have z : t≤delay u := by unfold delay Bell.delay periods;omega
      rw [(Pin.ready _).exterior (send u d).1 z 2 (by decide),
        (Pin.ready _).exterior p z 2 (by decide)]
    rw [←Pin.Passage.splice,←run_add,Nat.add_sub_of_le (by omega),witness]
  rw [e,←q]
  exact Pin.Passage.record p (Pin.ready _)

theorem flipped (h : u.Clear d i) (l : i<2*u.r) :
    (∃v,Pin.Passage.pair (movie u d i) v) ↔
      ∃j,j<2*u.r ∧ event u d i (changed u d i) j=true :=
  (receive h l).detects.trans (counted ..)

end Rule30.Penta.Splice.Signal.Fork
