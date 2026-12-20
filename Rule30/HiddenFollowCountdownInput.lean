import Rule30.HiddenFollowCountdownProgram

/-!
A single board supplies arbitrary finite operands, a two-input
trigger and the unbounded countdown background. The fixed monitor
at sites 0 through 9 needs neither date nor program length.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile

def header (a b : Bool) (n : Nat) : Row := fun i =>
  if i<port n then Tap.background 4 (160-i).toNat
  else if i<port n+1193 then Spark.plate.testBit (i-port n).toNat
  else Spark.east a b (i-(port n+1193))

def load (a b : Bool) (u : Data) := place (header a b u.length) (port u.length) 5 (slots u)
def alarm := detector 161

theorem watch (x : Row) : alarm.fires x ↔ Strip x 0 10 343 := fires x 161

variable (a b : Bool) (u : Data)

theorem west (i : Int) (l : i<161) :
    load a b u i=Tap.background 4 (160-i).toNat := by
  rw [load,untouched _ _ _ _ _ (.inl (by rw [location];omega)),
    header,if_pos (by unfold port;omega)]

theorem east (i : Int) (l : 0≤i) :
    load a b u (port u.length+1193+i)=Spark.east a b i := by
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),header,if_neg (by omega),if_neg (by omega),
    show port u.length+1193+i-(port u.length+1193)=i by omega]

theorem installed : On (load a b u) a b u := by
  refine ⟨⟨?_,east a b u⟩,cold _ _ _ _,Tap.supply (west a b u)⟩
  intro i l
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),header,if_neg (by omega),
    if_pos (by omega),show (port u.length+↑i-port u.length).toNat=i by omega]

theorem exterior :
    (∀i,i<161 → load a b u (i-40596)=load a b u i) ∧
    ∀i,port u.length+1333≤i →
      load a b u i=lane false 0 (i-(port u.length+1193)) := by
  constructor
  · intro i l
    rw [west a b u _ (by omega),west a b u _ l,
      show (160-(i-40596)).toNat=(160-i).toNat+40596 by omega,Tap.periodic]
  intro i l
  have v := east a b u (i-(port u.length+1193)) (by omega)
  rw [show port u.length+1193+(i-(port u.length+1193))=i by omega,Spark.east,
    HiddenSpark.untouched _ _ _ _ (.inr (by omega)),braid,Relay.labels_eq,if_neg (by omega)] at v
  exact v

theorem absent (l : (a && b)=false) (t : Nat) :
    ¬alarm.fires (run (load a b u) t) := ((installed a b u).off l).never t

theorem first : alarm.fires (run (load true true u) (time (amount u))) ∧
    ∀t<time (amount u), ¬alarm.fires (run (load true true u) t) :=
  (installed true true u).hot.first

theorem decision : alarm.eventually (load a b u) ↔ (a && b)=true := by
  constructor
  · rintro ⟨t,h⟩
    cases e : a && b
    · exact False.elim (absent a b u e t h)
    rfl
  intro h
  rw [Bool.and_eq_true] at h
  rw [h.1,h.2]
  exact ⟨_,(first u).1⟩

theorem countdown (i : Nat) (l : i≤amount u) :
    run (load true true u) (time i) 0=decide (i=amount u) :=
  (installed true true u).hot.samples l

theorem continue_on (m : Nat) :
    run (load true true u) (time (amount u)+1776*m) (-612*↑m)=true := by
  have z := (installed true true u).hot.continues m
  rwa [show (161:Int)-161-612*↑m= -612*↑m by omega] at z

theorem causal (d : Bool) (m : Nat) :
    run (Relay.put (run (load true true u) (time (amount u))) 0 d)
      (1776*m) (-612*↑m)=d := by
  have z := (installed true true u).hot.causal d m
  rwa [show (161:Int)-161-612*↑m= -612*↑m by omega] at z

end Rule30.HiddenFollow.Phase.Countdown
