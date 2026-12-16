import Rule30.PentaSpliceSignalReserve

/-! When suppressing a last report restores the initial pair,
every physical stage of the next pass resumes that pair's actual
trajectory. The receiver and unconsumed tape are untouched. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
open Rotor.Front.Pair.Compass.Queue.Flare
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Bell (focus)
set_option Elab.async false
variable {u : Source} {d : Bool} {i j : Nat}

def film (u : Source) (d : Bool) (i t : Nat) :=
  if t<195*i+13 then run (row u d) t
  else run (veto (row u d) (195*i+13) (spot u i-4)) (t-(195*i+13))

theorem postFilm (v : Nat) (l : 195*i+13≤v) (u : Source) (d : Bool) :
    film u d i v=run (witness u d i) v := by
  rw [film,if_neg (by omega),←Pin.Passage.splice,←run_add,Nat.add_sub_of_le l,witness]

theorem first (u : Source) (d : Bool) (i : Nat) :
    film u d i (195*i+13) (spot u i-4)=(!run (row u d) (195*i+13) (spot u i-4)) := by
  rw [film,if_neg (by omega),Nat.sub_self,run,veto,if_pos rfl]

theorem window (h : u.Clear d i) (l : i+1=u.r)
    (z : update u i (some (changed u d i))=some d) (j : Nat) (g : j≤u.r) :
    Bench (run (witness u d i) (195*(u.r+j))) u (u.r+j) (live u d j) := by
  induction j with
  | zero =>
    have q := reset h (by omega : i<2*u.r)
    rw [setNow h,z,l] at q
    exact q
  | succ j ih =>
    have q := Signal.later (ih (by omega)) (by omega)
    have e : advance u (u.r+j) (live u d j)=advance u j (live u d j) := by
      simp only [advance,update,mode,bit,Nat.add_comm u.r j,u.loop.2 _ (Nat.zero_le _)]
    rw [←run_add,←Nat.mul_succ,e] at q
    exact q

theorem second (h : u.Clear d i) (l : i+1=u.r)
    (z : update u i (some (changed u d i))=some d) (j : Nat) (g : j≤u.r) :
    Bench (film u d i (195*(u.r+j))) u (u.r+j) (live u d j) := by
  rw [postFilm _ (by omega)]
  exact window h l z j g

theorem again (h : u.Clear d i) (l : i+1=u.r)
    (z : update u i (some (changed u d i))=some d) (j : Nat) (g : j≤u.r) :
    film u d i (195*(u.r+j)) (spot u (u.r+j)+3)=true ↔
      CTS.halted (u.atStep d (2*j)) := by
  have r := latch (second h l z j g)
  rw [focus,Int.add_comm] at r
  rw [r,←hit]
  cases live u d j <;> simp

theorem verdict (h : u.Clear d i) (l : i+1=u.r)
    (z : update u i (some (changed u d i))=some d) :
    Pin.Passage.Verdict (movie u d i) (live u d u.r).isNone (due u) := by
  have q := window h l z u.r (Nat.le_refl _)
  rw [←Nat.two_mul] at q
  have a := (sendFrom q).2
  have b := (delivery h (by omega : i<2*u.r)).2
  rw [←a,b]
  exact receive h (by omega)

end Rule30.Penta.Splice.Signal.Fork
