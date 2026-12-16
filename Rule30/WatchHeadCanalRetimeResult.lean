import Rule30.WatchHeadCanalRetimeClock

/-! At any distance the ordinary runs reproduce the two timing
rails at the next station. On diagnostic copies a fixed sequence of
low contacts composes unary functions on the same arrival windows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Meter.Thirteen.Split
open Meter.Thirteen

variable {x : Row} {G : Nat → Gate} {a : Bool} {n : Nat}

theorem clocked (h : Line.Start x n (a,true)) (f : finite G n) :
    Cycle.Miss (road x n G) (Line.arrival n (exitBit G n a)) := by
  let u := exitBit G n a
  let j := Line.lap n u
  have e : Cycle.date j+5=endTime n u := by
    unfold Cycle.date j Line.lap Link.lap endTime;omega
  have p : Fire (road x n G (Cycle.date j+5)) := by
    rw [e]
    have v := (detector h G).1
    exact ⟨v.1,v.now.2⟩
  have q : ∀i<Cycle.date j+5,road x n G i (-3)=beat 3 i := by
    rw [e]
    exact fun i l => lower h f (Nat.le_of_lt l) 3
  have v := Cycle.fromZero q p (by rw [e];exact future x u f)
  rw [show Line.arrival n (exitBit G n a)=Cycle.date j+13 by
    change Line.arrival n u=_
    have b : ∀v,bell v=21+13*v.toNat := by intro v;cases v <;> decide
    rw [Line.arrival,b]
    unfold endTime at e
    omega]
  exact v.2.2.2

theorem contacts (h : Line.Start x n (a,true)) (G : Nat → Gate) (j : Nat) :
    let d := station (inlet n) j
    let t := 155+129*j
    let y := road x n G
    let v := bits G a j
    (G j=.wire → y (t+3) (d-6)=v ∧ y (t+27) (d-17)=(!v)) ∧
    (G j=.early → y (t+3) (d-6)=v) ∧
    (G j=.late → y (t+27) (d-17)=(!v)) ∧
    (G j=.invert → y t (d-11)=true ∧ y (t+3) (d-13)=true) := by
  have r := (enters h).stage G j
  rw [nextStation] at r
  dsimp only
  have c (i : Nat) : road x n G (155+129*j+i)=chunk (run x 155) (inlet n) G j i := by
    rw [Nat.add_assoc,after];rfl
  rw [c,c,show 155+129*j=155+129*j+0 by omega]
  rw [c]
  let d := station (inlet n) j
  rw [show station (inlet n) j-6=d-41+35 by unfold d;omega,
    show station (inlet n) j-17=d-41+24 by unfold d;omega,
    show station (inlet n) j-11=d-41+30 by unfold d;omega,
    show station (inlet n) j-13=d-41+28 by unfold d;omega]
  refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> rw [e] at r
  · exact r.wire
  · exact r.early
  · exact r.late
  exact r.invert

theorem natural (h : Line.Start x n (a,true)) (j : Nat) :
    let d := station (inlet n) j
    let t := 155+129*j
    run x (t+3) (d-6)=a ∧ run x (t+27) (d-17)=(!a) := by
  have v := (contacts h (fun _ => .wire) j).1 rfl
  rwa [original,unchanged] at v

theorem result (h : Line.Start x n (a,true)) (f : finite G n) :
    let y := road x n G
    let u := exitBit G n a
    Pulse (y (endTime n u)) 0 ∧
    (∀i<endTime n u,¬hit (y i) 0) ∧
    Cycle.Miss y (Line.arrival n u) :=
  ⟨(detector h G).1,(detector h G).2,clocked h f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
