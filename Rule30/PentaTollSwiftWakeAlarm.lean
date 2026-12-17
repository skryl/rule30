import Rule30.PentaTollSwiftWakeFire

/-!
One clock contact and one register contact at fixed physical sites
recognize the NAND result at every later turn. A two-tick clock
suffices. An alternative comparison uses the first moving digit in
the very same run. Neither listener tracks previous turns or
evaluates an instruction table.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Fire
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem launch {x : Row} (h : Ready x) :
    ∃ a, Eye.Boarding (drift x 10270 (-4740)) flipStation.tape a := by
  obtain ⟨q,b,v⟩ := h
  have u := Key.burst.carries flipStation.destination (q,b)
    (y:=Rule30.Penta.Toll.gate (Eye.flight flipStation.tape))
    (x:=x) ⟨v.base.trans flipStation.steady,v.data⟩
  have g := egress (y:=Eye.flight flipStation.tape) u
  rw [Rule30.Penta.Toll.more] at g
  exact ⟨_,g⟩

theorem clock (q b : Bool) : Sync.Timed (row q b) := by
  have g (k : Nat) :
      ∃ a, Eye.Boarding (Toll.fixed (run (row q b) (depart k))) flipStation.tape a := by
    rw [show depart k=69537*k+10270 by unfold depart Holly.Home.period;omega,run_add]
    cases k with
    | zero => exact ⟨_,fly q b⟩
    | succ k =>
      rw [show 69537*(k+1)=69537+69537*k by omega,run_add]
      exact launch ((first q b).1.all k)
  refine ⟨fun k=>Eye.launchState (g k).choose,⟨fun k=>?_⟩,?_⟩
  · exact ⟨flipStation.tape,Or.inr ⟨_,rfl,(g k).choose_spec⟩⟩
  intro k
  dsimp only
  cases (g k).choose <;> decide

def alarm (x : Row) (t : Nat) :=
  Sync.Signal x t ∧ run x (t+69537) 5≠decide (t%2=1)

def compareRay (x : Row) (t : Nat) :=
  Sync.Signal x t ∧ run x (t+69537) 5≠Ruler.frame x t 15

theorem reference (q b : Bool) (t : Nat) :
    Ruler.frame (row q b) t 15=decide (t%2=1) := by
  obtain ⟨r,h,_,_,a⟩ := register q b
  have z : r 0=15 := a ⟨0,by decide⟩
  induction t with
  | zero =>
    have g := (loaded q b).bit 0 15
    change Ruler.frame (row q b) 0 15=_
    exact g.trans (by cases q <;> cases b <;> decide +kernel)
  | succ t ih =>
    have g := h.flip 0 t
    rw [z,show 1*2^0=1 by decide,ih] at g
    rw [g]
    by_cases l : t%2=1
    · simp [l,show (t+1)%2≠1 by omega]
    simp [l,show (t+1)%2=1 by omega]

theorem equivalent (q b : Bool) (t : Nat) :
    compareRay (row q b) t ↔ alarm (row q b) t := by
  rw [compareRay,reference,alarm]

theorem exactTest (q b : Bool) (t : Nat) :
    alarm (row q b) t ↔ (∃ k,t=69537*k) ∧ run (row q b) 1 5=true := by
  rw [alarm,(clock q b).aligned]
  have check (k : Nat) :
      (run (row q b) (69537*k+69537) 5≠decide ((69537*k)%2=1)) ↔
        run (row q b) 1 5=true := by
    rw [←Nat.mul_succ,phase,show (69537*k)%2=k%2 by omega]
    exact (show ∀ a c : Bool, ((a ^^ c)≠c) ↔ a=true by decide) _ _
  exact and_congr_right (fun ⟨k,e⟩ => by rw [e];exact check k)

theorem reports (q b : Bool) (t : Nat) :
    alarm (row q b) t ↔ (∃ k,t=69537*k) ∧ (q && b)=false := by
  rw [exactTest,(loaded q b).physical.1,Bool.not_eq_true']

theorem late (q b : Bool) (t : Nat) :
    (∃ u,t≤u ∧ u<t+69537 ∧ alarm (row q b) u) ↔ (q && b)=false := by
  constructor
  · rintro ⟨u,_,_,v⟩
    exact ((reports q b u).mp v).2
  intro l
  let k := (t+69536)/69537
  refine ⟨69537*k,?_,?_,(reports q b _).mpr ⟨⟨k,rfl⟩,l⟩⟩ <;> unfold k <;> omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Fire
