import Rule30.CompassBellApertureSevenSoundPortRivetTallyContact

/-! Enter a packet already part-way through one ordinary
crossing. Reuse the verified suffix of the standard table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def link (endAt : Canal.Stage) : Nat → Canal.Stage → List Canal.Stage → Bool
  | t,d,[] => d.valid endAt t
  | t,d,e::es => d.valid e t && link endAt (t+1) e es

def here : Canal.Stage → List Canal.Stage → Canal.Stage
  | d,[] => d
  | _,e::es => here e es

variable {a b : Canal.Stage} {xs ys : List Canal.Stage} {p : Nat}

theorem prefixCheck (h : Canal.check p a (xs++ys)=true) :
    Canal.check (p+xs.length) (here a xs) ys=true := by
  induction xs generalizing a p with
  | nil => exact h
  | cons e es ih =>
    rw [List.cons_append,Canal.check,Bool.and_eq_true] at h
    rw [List.length_cons,here,show p+(es.length+1)=p+1+es.length by omega]
    exact ih h.2

theorem linkCheck (u : link b p a xs=true)
    (h : Canal.check (p+xs.length+1) b ys=true) :
    Canal.check p a (xs++b::ys)=true := by
  induction xs generalizing a p with
  | nil => exact Bool.and_eq_true_iff.mpr ⟨u,h⟩
  | cons e es ih =>
    rw [link,Bool.and_eq_true] at u
    rw [List.length_cons,show p+(es.length+1)=p+1+es.length by omega] at h
    rw [List.cons_append,Canal.check,Bool.and_eq_true]
    exact ⟨u.1,ih u.2 h⟩

def join := here Canal.start (Canal.crossing.take 29)
def rest := Canal.crossing.drop 29

theorem common : Canal.check 41 join rest=true := by
  have a := Canal.crossed
  rw [←List.take_append_drop 29 Canal.crossing] at a
  have b := prefixCheck a
  rw [List.length_take,Canal.width] at b
  exact b

theorem extent : rest.length=100 := by
  rw [rest,List.length_drop,Canal.width]

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
