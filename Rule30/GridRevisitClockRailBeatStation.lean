import Rule30.GridRevisitClockRailBeatSync

/-!
On the ordinary two-sided Rule 30 orbit, watch site zero starting
at tick zero. Even while the program is running upstream the tap
gives its exact heartbeat. No scheduled start of observation is
assumed.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

structure Station (y : Row) (s n d m k : Nat) : Prop where
  launch : ∀r, Live (steps (snapshot y (s+r)) d) (r+n) k
  align : s+d+1=n+60*m
  room : 5*d+16≤60*m

variable {y : Row} {s d m j : Nat}

def clock (d t : Nat) := normal (12-d%12+t)
def due (d m k : Nat) := d+12*(k+15*m)+4

theorem phaseAt (e : 5*i+16+j=60*m) : bar i j=normal (12-i%12) := by
  have g : ∀v : Fin 12, bar v.val (104-5*v.val)=normal (12-v.val) := by
    decide +kernel
  have u := g ⟨i%12,by omega⟩
  dsimp only at u
  unfold bar Stage.periodic phaseBits at *
  rwa [show i%3=i%12%3 by omega,show j%60=(104-5*(i%12))%60 by omega]

theorem Station.prefix (h : Station y s n d m k) (l : t≤d) :
    Rule30.run y t 0=clock d t := by
  let r := 2*t+1
  have a := (h.launch r).feed
  have z : drop (steps (steps (snapshot y (s+r)) t) (d-t)) (r+n)=stock := by
    rw [←steps_add,Nat.add_sub_of_le l];exact a
  have w := recover z
  have b := h.align
  have f := h.room
  let j := 60*m-(5*(d-t)+16)
  have pos : 5*(d-t)+16+j=60*m := by unfold j;omega
  have q := (congrFun w j).trans (phaseAt pos)
  rw [drop,view _ _ _ _ (by unfold r at *;omega),
    show (↑(s+r:Nat)+↑t-↑(r+n+15+4*(d-t)+j:Nat):Int)=0 by omega] at q
  unfold clock normal
  rw [q,normal,show (12-(d-t)%12)%12=(12-d%12+t)%12 by omega]

theorem Station.tail (h : Station y s n d m k) (t : Nat) :
    let r := 2*(d+t)+1
    Rule30.run y (d+t) 0=traceAt (steps (snapshot y (s+r)) d) (r+n+60*m) t := by
  have b := h.align
  dsimp only
  rw [traceAt,←steps_add,view _ _ _ _ (by omega)]
  congr 1;omega

theorem Station.quiet (h : Station y s n d m k) (l : t<due d m k+2) :
    Rule30.run y t 0=clock d t := by
  by_cases a:t≤d
  · exact h.prefix a
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge a))
  rw [h.tail,((h.launch _).seek m).normal (by unfold due at l;omega)]
  unfold clock normal
  rw [show (12-d%12+(d+u))%12=u%12 by omega]

theorem Station.report (h : Station y s n d m k) :
    Rule30.run y (due d m k+2) 0=true ∧ clock d (due d m k+2)=false := by
  rw [due,Nat.add_assoc d,Nat.add_assoc d,show (12*(k+15*m)+4+2)=12*(k+15*m)+6 by omega,
    h.tail,((h.launch _).seek m).breaks.1]
  unfold clock normal
  rw [show (12-d%12+(d+(12*(k+15*m)+6)))%12=6 by omega]
  decide

def sees (y : Row) := hit (fun t => Rule30.run y t 0)

theorem Station.first (h : Station y s n d m k) :
    sees y (due d m k) ∧ ∀t<due d m k,¬sees y t := by
  constructor
  · simp only [sees,hit]
    rw [h.quiet (by omega),h.quiet (by omega),h.report.1]
    unfold clock due normal
    rw [show (12-d%12+(d+12*(k+15*m)+4))%12=4 by omega,
      show (12-d%12+(d+12*(k+15*m)+4+1))%12=5 by omega]
    decide
  intro t a
  simp only [sees,hit]
  rw [h.quiet (by omega),h.quiet (by omega),h.quiet (by omega)]
  unfold clock
  rw [←Nat.add_assoc _ t 1,←Nat.add_assoc _ t 2]
  exact silent (12-d%12+t)

end Rule30.Grid.Revisit.ClockRail.Beat
