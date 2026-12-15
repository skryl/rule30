import Rule30.CompassBellApertureSevenSoundPortSpoolStep

/-! Only the optional final zero alters a data cell. The pulse bits
and input size are otherwise identical within each pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane rail Dark)
open Watched.Control.Seven.Edge

def seed (r : Nat) (a : Bool) := Stride.install (3*r) r a
def limit (r : Nat) (a : Bool) := if a then r else 2*r
def ok (r : Nat) (a : Bool) := 0<r ∨ a=false

theorem pin (r : Nat) (a : Bool) :
    seed r a (lane r+7)=a ∧ ∀i,i≠lane r+7 → seed r a i=seed r false i :=
  Stride.input (3*r) r a

theorem placement (r : Nat) : seed r false=lay (2132*↑r+82) 11 0xadb := by
  change lay (lane (3*r+r)+82) 11 0xadb=_
  rw [show lane (3*r+r)=2132*↑r by unfold lane;omega]

theorem loaded (r : Nat) (a : Bool) (l : ok r a) :
    Frame (run (seed r a) 235) .a 0 (limit r a) a := by
  refine ⟨?_,fun _ _=>rfl,?_⟩
  · cases a
    · have s := (Stride.setupPulse (3*r) r).transfer.2
      rw [show lane (3*r+r)+82-41=lane 0+lane (rail (limit r false) false)+41 by
        simp [lane,rail,limit];omega] at s
      exact ⟨_,s,by rw [←run_add];rfl⟩
    rw [show lane 0+lane (rail (limit r true) true)=lane r by simp [lane,rail,limit]]
    exact sealA (Stride.startLock (3*r) r) (by decide) (by decide)
  intro e g
  subst a
  simp [limit] at e
  simp [ok,e] at l

theorem initial (r : Nat) (a : Bool) (l : ok r a) :
    Running (start r a) (run (seed r a) 235) 0 := by
  rw [entry]
  exact (loaded r a l).loaded

theorem before (r : Nat) (a : Bool) : Dark (seed r a) 235 :=
  fun i v=>Stride.before (3*r) r a i (by omega)

theorem exact (r : Nat) (a : Bool) (l : ok r a) :
    Halts CTS.next CTS.halted (start r a) ↔ Sound.alarmBit.eventually (seed r a) := by
  rw [sim.correct (show sim.Rel (start r a) (run (seed r a) 235) from
    ⟨_,initial r a l⟩)]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨235+t,by rwa [run_add]⟩
  rintro ⟨t,h⟩
  have e : ¬t<235 := fun u=>before r a t u h
  exact ⟨t-235,by rwa [←run_add,show 235+(t-235)=t by omega]⟩

theorem firstBreak (r : Nat) : Sound.Break (seed r false) (259+6708*r) := by
  rw [show 259+6708*r=259+1677*(3*r+r) by omega]
  exact Stride.firstBreak (3*r) r

theorem stored (r : Nat) :
    Sound.Rings (seed r true) ∧ ¬Sound.alarmBit.eventually (seed r true) :=
  Stride.running (3*r) r

theorem decision (r : Nat) (a : Bool) (l : ok r a) :
    Halts CTS.next CTS.halted (start r a) ↔ a=false := by
  rw [Spool.exact r a l]
  cases a
  · exact iff_of_true ⟨_,(firstBreak r).first.1⟩ rfl
  exact iff_of_false (stored _).2 (by decide)

def count (w : List Bool) := w.length/4
def extra (w : List Bool) := w.length%4 == 1
def width (r : Nat) := 2132*r+98

def code : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin (width (count w)) =>
    seed (count w) (extra w) (1+↑i.val)

def supported (w : List Bool) := ∃r a,ok r a ∧ w=input r a

theorem encoded (w : List Bool) : code.row w=seed (count w) (extra w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i≤0
  · rw [if_pos (by omega),wall_read,show ((1:Int)-i-1)=(0:Int)-i by omega]
    have u := Stride.wall (3*count w) (count w) (extra w) ((0:Int)-i).toNat
    rw [show (0:Int)-↑((0:Int)-i).toNat=i by omega] at u
    exact u.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  next g =>
    simp only [List.length_ofFn,width] at g
    rw [(pin _ _).2 i (by unfold lane;omega),placement,lay,if_neg (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xadb<2^16 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀j,(⟨[false],by decide⟩ : Period).read j=false by intro j;simp [Period.read]) _

theorem parse (r : Nat) (a : Bool) :
    count (input r a)=r ∧ extra (input r a)=a := by
  cases a <;> simp [count,extra,inputSize] <;> omega

theorem result {w : List Bool} (h : supported w) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ Sound.alarmBit.eventually (code.row w) := by
  obtain ⟨r,a,l,rfl⟩ := h
  rw [encoded,(parse r a).1,(parse r a).2]
  exact Spool.exact r a l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
