import Rule30.TagRelayApexBeat

/-! Raising the sensor for a nonempty Apex label starts the phase-5
carrier. The 47-tick launch uses only six cells east of the sensor.
Every other phase supplies at least sixteen such stock cells. -/
namespace Rule30.TagRelay.Apex.Reset
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass (stock bit Lane)
open Rule30.Packet (Has)
open Ruler (frame)
open Fir (view)

variable {x y : Row} {i : Nibble} {j : Int} {n t : Nat}

/-- Sensor position in the coordinate frame moving right at unit speed,
1,453 ticks after the common 662-tick launch. -/
def raised (x : Row) : Row := fun j => if j= -1692 then true else frame x 1453 j

private theorem room (i : Nibble) (p : i≠5) :
    tick i≤1453 ∧ -1676+↑(1453-tick i:Nat)≤gap i-2+↑((1453-tick i)/10:Nat) := by
  decide +revert +kernel

theorem stock_before (h : Transit.Entered plan x i) (p : i≠5) (l : j≤ -1676) :
    frame x 1453 j=stock 1543 j := by
  have g : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.2
  have a := room i p
  have u := Ash.corridor g (r:=1453-tick i) (i:=j) (by omega)
  rwa [←Ruler.add,show tick i+(1453-tick i)=1453 by omega,
    show 90+tick i+(1453-tick i)=1543 by omega] at u

private def seed : Nat := 0x14fd6951d5cd4e3678b2e866f0
private def goal : Nat := 0x8d4e3678b2e86
private def path : Nat := 0x1fffffffffffffffed191811191810111855d5d5d5d5d5d5d5ac6c684464684844615f5f5f5f5f5f5f5eb991a9119981291185ddfdddfdddfdddfaa2c6a4c6628484c61cfafcbafcfafcbae7df5fd75fdf5fd75cffffffffffffffffb464604464604044615757575757575756b1b1a11191a12111857d7d7d7d7d7d7d7ae646a4466604a4461777f777f777f777ea8b1a93198a12131873ebf2ebf3ebf2eb9f7d7f5d7f7d7f5d73fffffffffffffffed19181119181011185591d591d591d591ac4c484444484844004d4c4d4c4d4c4d4c888089008880090080888908888889088989880888810808881571557155715571480a1800180a10001842c0c2c0c2c0c2c0a820400000284200002a0803002a080300421206100012020000424042400240c24050c858c8904848c81cdadc1adcdadc1ac44c5c845c4c5c845ce4e4a444c4a424448a7a7a7a7a7a7a7a75cc8d4884cc0948840ecfcecfcecfcecfd50615263304042630e6d7e457e6d7e4573cfafcaafcfafcaae79f5f975f9f5f975cfbebfaebfbebfaeb9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem works :
    Sixteen.Ending.check 52 goal 47 101 seed 18446744073709551615 path=true := by
  decide +kernel

private theorem startBit (k : Fin 101) :
    seed.testBit k.val=(if (-1786:Int)+↑k.val= -1692 then true else stock 1543 (-1786+↑k.val)) :=
  by decide +revert +kernel

private theorem endBit (k : Fin 52) :
    goal.testBit k.val=(if (-1786:Int)+↑k.val= -1736 then false else stock 1590 (-1786+↑k.val)) :=
  by decide +revert +kernel

private theorem lower (h : Transit.Entered plan x i) (p : i≠5) (l : j+2*↑t< -1692) :
    frame (raised x) t j=stock (1543+t) j := by
  rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
  apply light_cone
  intro k _ u
  rw [raised,if_neg (by omega),stock_before h p (by omega)]

theorem arrived (h : Transit.Entered plan x i) (p : i≠5) (l : j≤ -1735) :
    frame (raised x) 47 j=(if j= -1736 then false else stock 1590 j) := by
  by_cases a : j< -1786
  · rw [if_neg (by omega)]
    exact lower h p (by omega)
  have z : Has (view (raised x) (-1786)) 0 101 seed := by
    intro k u
    have e := startBit ⟨k,u⟩
    rw [view,Int.zero_add,raised,stock_before h p (by omega)]
    exact e
  let r := (j+1786).toNat
  have e : -1786+↑r=j := by unfold r;omega
  have v := ((Sixteen.Ending.begin z).advance works).1 r (by unfold r;omega)
  have u := endBit ⟨r,by unfold r;omega⟩
  dsimp only at u
  rw [e] at u
  rw [v,frame,Fir.view_run,view] at u
  rw [frame,←u,show (-1786:Int)+(0+↑r+↑(47:Nat))=j+↑(47:Nat) by omega]

theorem lane (h : Transit.Entered plan x i) (p : i≠5) :
    Lane .right (frame (raised x) 47) 1590 (-1739) := by
  refine ⟨by unfold Rotor.Front.Pair.Compass.Aligned;decide,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro k l
    change k<5 at l
    rw [arrived h p (by omega)]
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro k l
  rw [arrived h p (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

def flight (n : Nat) := 47+10*n

private theorem protected_edge (h : Transit.Entered plan x i) (p : i≠5)
    (d : 148≤n) (u : t≤flight n) (v : j<plan.rail n) :
    frame (raised x) t j=stock (1543+t) j := by
  have z : plan.rail n= -1736-9*↑n := rfl
  unfold flight at u
  by_cases l : t<47
  · exact lower h p (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Ruler.add,←Nat.add_assoc]
  by_cases a : s<10*n
  · exact Ivy.secure (lane h p) n s a j (by omega)
  rw [show s=10*n by omega,Ivy.reached ((lane h p).right n).1 j (by omega),if_neg (by omega)]

private theorem deliver (h : Transit.Entered plan x i) (p : i≠5) (v : j≤plan.rail n+1) :
    frame (raised x) (flight n) j=
      (if j=plan.rail n then false else stock (1543+flight n) j) := by
  have z : plan.rail n= -1736-9*↑n := rfl
  rw [flight,Ruler.add,←Nat.add_assoc,
    Ivy.reached ((lane h p).right n).1 j (by omega),show -1739-9*↑n+3=plan.rail n by omega]

private theorem common (e : ∀j,plan.rail n-2≤j → x j=y j) (a : plan.rail n-2≤j) :
    frame (raised x) t j=frame (raised y) t j := by
  refine Ruler.same (a:=plan.rail n-2) ?_ _ _ a
  intro k l
  rw [raised,raised,Ruler.same e _ _ l]

/-- The entire western program, including the two moving clock wires,
is unchanged at each tick through the point of contact. -/
theorem west (h : Transit.Sent plan x n i) (p : i≠5)
    (u : t≤flight n) (v : j<plan.rail n) :
    frame (raised x) t j=frame x (1453+t) j := by
  induction t generalizing j with
  | zero =>
    have z : plan.rail n= -1736-9*↑n := rfl
    rw [Ruler.origin,raised,if_neg (by omega),Nat.add_zero]
  | succ t ih =>
    by_cases a : j<plan.rail n-2
    · rw [advance,Nat.add_succ,advance,ih (by omega) (by omega),ih (by omega) (by omega),
        ih (by omega) (by omega)]
    have d : plan.date n=1500+10*n := rfl
    have r := h.fence (t:=1453+(t+1)) (by unfold flight at u;omega) (by omega) v
    obtain ⟨l,y,w,e⟩ := h
    rw [common e (by omega),protected_edge w p l u v,r]
    change stock (1543+(t+1)) j=stock (90+(1453+(t+1))) j
    rw [←Nat.add_assoc 90 1453]

theorem contact (h : Transit.Sent plan x n i) (p : i≠5)
    (a : plan.rail n≤j) (v : j≤plan.rail n+1) :
    frame (raised x) (flight n) j=
      (if j=plan.rail n then false else stock (1543+flight n) j) := by
  obtain ⟨_,y,w,e⟩ := h
  rw [common e (by omega),deliver w p v]

/-- A direct packed readout of the column during the first 47 ticks. -/
def burst : Nat := 0x5fd007fc15f9

set_option maxRecDepth 4000 in
private theorem read_burst (r : Fin 47) :
    (Rule30.Packet.evolve seed r.val).testBit (94-r.val)=burst.testBit r.val :=
  by decide +revert +kernel

private theorem short (h : Transit.Entered plan x i) (p : i≠5) (l : t<47) :
    frame (raised x) t (-1692-↑t)=burst.testBit t := by
  have z : Has (view (raised x) (-1786)) 0 101 seed := by
    intro k u
    rw [view,Int.zero_add,raised,stock_before h p (by omega)]
    exact startBit ⟨k,u⟩
  have a : 94-t<Apex.room t 101 path := by
    exact bounds (n:=101) (c:=path) (t:=47) (j:=94) (by decide +kernel) l
  have v := ((Sixteen.Ending.begin z).advance (shorter works (Nat.le_of_lt l))).1 (94-t) a
  have u := read_burst ⟨t,l⟩
  dsimp only at u
  rw [v,frame,Fir.view_run,view] at u
  rw [frame,←u,
    show (-1786:Int)+(0+↑(94-t:Nat)+↑t)= -1692-↑t+↑t by omega]

theorem column (h : Transit.Sent plan x n i) (p : i≠5)
    (a : plan.rail n-2≤ -1692-↑t) :
    frame (raised x) t (-1692-↑t)=
      if t<47 then burst.testBit t else stock (1543+t) (-1692-↑t) := by
  obtain ⟨_,y,w,e⟩ := h
  rw [common e a]
  by_cases l : t<47
  · rw [if_pos l,short w p l]
  rw [if_neg l]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Ruler.add,←Nat.add_assoc]
  exact Ash.corridor (lane w p) (by omega)

end Rule30.TagRelay.Apex.Reset
