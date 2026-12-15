import Rule30.CompassBellApertureSevenSoundPortMeetRaw

/-! Two independently approaching flags. The western front
raises two adjacent bits. The eastern packet can cancel this
release with its own neighboring bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (east)

def mask (x : Row) := Sentry.flip (Sentry.flip x 7) 6
def date (k : Nat) := 232+1677*k
def pin (k : Nat) : Int := 7-↑(date k)
def west (k : Nat) : Row :=
  Latch.fit Compare.base (date k) 7 (mask (run Compare.base (date k)))
def row (m n : Nat) : Row := fun i => if i≤0 then west m i else east n i
def leftSize (k : Nat) := 533*(19+129*k)

variable {x y : Row} {m n t : Nat} {i : Int}

theorem outside (h : i≠6) (g : i≠7) : mask x i=x i := by
  simp only [mask,Sentry.flip,Tower.trial,if_neg h,if_neg g]

theorem six (x : Row) : mask x 6= !x 6 := by simp [mask,Sentry.flip,Tower.trial]
theorem seven (x : Row) : mask x 7= !x 7 := by simp [mask,Sentry.flip,Tower.trial]

theorem sides (m n : Nat) :
    (∀ i≤0,row m n i=west m i) ∧ (∀ i>0,row m n i=east n i) :=
  ⟨fun _ h=>if_pos h,fun _ h=>if_neg (by omega)⟩

theorem target (m : Nat) :
    run (west m) (date m)=mask (run Compare.base (date m)) := by
  funext i
  have e := congrFun (Latch.fitted Compare.base (date m) 7
    (mask (run Compare.base (date m)))).1 i
  change run (west m) (date m) i=(if i≤7 then _ else run Compare.base (date m) i) at e
  rw [e]
  split
  · rfl
  rw [outside (by omega) (by omega)]

theorem westFlight (m t : Nat) :
    Rightmost (run (west m) t) (run Compare.base t) (pin m+↑t) := by
  suffices h : Rightmost (west m) Compare.base (pin m) from h.after t
  have a : ∀i>pin m,west m i=Compare.base i :=
    fun i g => (Latch.fitted Compare.base (date m) 7
      (mask (run Compare.base (date m)))).2 0 (by omega) i (by unfold pin at g;omega)
  have b : run (west m) (date m) 7≠run Compare.base (date m) 7 := by
    rw [target,seven]
    cases run Compare.base (date m) 7 <;> decide
  obtain ⟨j,h⟩ := exists_rightmost (fun e=>b (by rw [e])) a
  have f : Rightmost (run (west m) (date m)) (run Compare.base (date m)) 7 := by
    refine ⟨b,?_⟩
    intro i hi
    rw [target,outside (by omega) (by omega)]
  have z := (h.after (date m)).unique f
  rwa [show pin m=j by unfold pin;omega]

theorem leftTail (m : Nat) : Lower (west m) (-↑(leftSize m)) 0 := by
  have h : Lower (run (west m) (date m)) 0 (date m) := by
    intro j
    rw [target,outside (by omega) (by omega),Sound.Port.wall]
  have e : Lower (run (west m) (date m)) (0-41*↑(10:Nat)) 8 :=
    (lowerMany h 10).phase (by unfold date;omega)
  have q := lowerMany (Latch.west e) 5
  rw [show (0:Int)-41*↑(10:Nat)-41*↑(date m)-41*↑(5:Nat)= -↑(leftSize m) by
    unfold leftSize date;omega] at q
  exact q.phase (by decide)

theorem flight (m n t : Nat) :
    Rightmost (run (row m n) t) (run (east n) t) (pin m+↑t) := by
  suffices h : Rightmost (row m n) (east n) (pin m) from h.after t
  have z : pin m≤0 := by unfold pin date;omega
  have f : Rightmost (west m) Compare.base (pin m) := by
    simpa only [run,Int.natCast_zero,Int.add_zero] using westFlight m 0
  refine ⟨?_,?_⟩
  · rw [(sides m n).1 _ z,Meet.shared n _ z]
    exact f.1
  intro i hi
  by_cases l : i≤0
  · rw [(sides m n).1 _ l,Meet.shared n _ l,f.2 _ hi]
  exact (sides m n).2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
