import Rule30.PentaTollSwiftBootSoloBounceBlank

/-! Every reflected packet, even with a completely blank eastern
side, has an unbounded sequence of locally recognizable visits.
The emitted bit determines the exact time to the next visit. This
claim needs no hypothesis about the order of future pickups. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def Active (x : Row) := ∃q b,Five.Held x p.tape (Key.burst.addr (q,b))
def visit (x : Row) (t : Nat) := Sync.Signal x t ∧ run x t 5=true
def waitTime (x : Row) (t : Nat) := if run x (t+1) 3 then 139074 else 69537

variable {x : Row}

theorem active (b : Bool) (e : Row) : Active (row b e) := ⟨false,b,start b e⟩

theorem Active.fly (h : Active x) :
    Eye.Boarding (drift x 10270 (-4740)) p.tape (p.update (x 5) (x 4)) := by
  obtain ⟨q,b,v⟩ := h
  have f : Five.Held x p.tape (EyeLatch.address q b) := v
  rw [(EyeLatch.read f).2.1,(EyeLatch.read f).1]
  have u := Key.burst.carries p.destination (q,b) (y:=Rule30.Penta.Toll.gate (Eye.flight p.tape))
    (x:=x) ⟨v.base.trans p.steady,v.data⟩
  have a := egress (y:=Eye.flight p.tape) u
  rw [Rule30.Penta.Toll.more] at a
  exact a

theorem Active.lamps (h : Active x) :
    run x 1 3=x 4 ∧ run x 3 4=(x 5 && !x 4) ∧ run x 3 3=(!x 5 && x 4) := by
  obtain ⟨q,b,v⟩ := h
  have f : Five.Held x p.tape (EyeLatch.address q b) := v
  rw [(EyeLatch.read f).2.1,(EyeLatch.read f).1]
  have r : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (Rule30.Penta.Toll.gate (Eye.flight p.tape))))
      (Key.burst.addr (q,b)) := ⟨v.base.trans p.steady,v.data⟩
  rw [Key.list,Five.Device.tape_append] at r
  exact meter r

theorem Active.advance (h : Active x) :
    Active (run x 69537) ∧ run x 69537 5=(!x 5 || !x 4) := by
  have a := Attach.landed h.fly
  have f := warm p.tape (p.update (x 5) (x 4)) (Attach.east (run x 69193))
  rw [←a,←run_add,show 69193+344=69537 by decide] at f
  have m (z : Row) (q b : Bool) (g : Five.Held z p.tape (Eye.state q b)) :
      Active z ∧ z 5=q :=
    ⟨⟨q,b,g⟩,(EyeLatch.read (q:=q) (b:=b) g).2.1⟩
  exact m _ _ _ f

theorem Active.always (h : Active x) (k : Nat) : Active (run x (69537*k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.advance.1

theorem Active.timed (h : Active x) : Sync.Timed x := by
  let q (k : Nat) := p.update (run x (69537*k) 5) (run x (69537*k) 4)
  have g (k : Nat) : Eye.Boarding (Toll.fixed (run x (depart k))) p.tape (q k) := by
    rw [show depart k=69537*k+10270 by unfold depart Holly.Home.period;omega,run_add]
    exact (h.always k).fly
  refine ⟨fun k=>Eye.launchState (q k),⟨fun k=>?_⟩,?_⟩
  · exact ⟨p.tape,Or.inr ⟨_,rfl,g k⟩⟩
  intro k
  dsimp only
  cases q k <;> decide

theorem Active.dates (h : Active x) (t : Nat) :
    visit x t ↔ (∃k,t=69537*k) ∧ run x t 5=true := by
  rw [visit,h.timed.aligned]

theorem Active.late (h : Active x) (t : Nat) :
    ∃u,t≤u ∧ u<t+139074 ∧ visit x u := by
  let k := (t+69536)/69537
  have a := (h.always k).advance.2
  by_cases f : run x (69537*k) 5=true
  · refine ⟨69537*k,?_,?_,(h.dates _).mpr ⟨⟨k,rfl⟩,f⟩⟩ <;> unfold k <;> omega
  rw [←run_add,show 69537*k+69537=69537*(k+1) by omega,Bool.eq_false_iff.mpr f] at a
  refine ⟨69537*(k+1),?_,?_,(h.dates _).mpr ⟨⟨k+1,rfl⟩,a⟩⟩ <;> unfold k <;> omega

theorem timing (hit : Nat → Prop) (q : Nat → Bool) (b d : Bool) (k : Nat)
    (dates : ∀t,hit t ↔ (∃i,t=69537*i) ∧ q t=true)
    (s : q (69537*k+69537)=(!true || !b))
    (a : q (69537*k+69537+69537)=(!(!true || !b) || !d)) :
    let t := 69537*k
    let z := t+(if b then 139074 else 69537)
    hit z ∧ ∀u,t<u → u<z → ¬hit u := by
  dsimp only
  cases b
  · rw [if_neg Bool.false_ne_true]
    refine ⟨(dates _).mpr ⟨⟨k+1,by omega⟩,s⟩,?_⟩
    intro u l m g
    obtain ⟨⟨j,rfl⟩,_⟩ := (dates _).mp g
    omega
  constructor
  · rw [if_pos rfl,show 69537*k+139074=69537*k+69537+69537 by omega]
    exact (dates _).mpr ⟨⟨k+2,by omega⟩,a⟩
  intro u l m g
  obtain ⟨⟨j,rfl⟩,w⟩ := (dates _).mp g
  rw [if_pos rfl] at m
  rw [show 69537*j=69537*k+69537 by omega,s] at w
  exact Bool.false_ne_true w

theorem Active.wait (h : Active x) (q : x 5=true) :
    run x 3 4=(!(run x 1 3)) ∧ run x 69537 5=(!true || !run x 1 3) ∧
      run (run x 69537) 69537 5=(!(!true || !run x 1 3) || !run x 69537 4) := by
  have s := h.advance.2
  have a := h.advance.1.advance.2
  have r := h.lamps
  rw [q,←r.1] at s
  rw [s] at a
  exact ⟨by rw [r.1,r.2.1,q,Bool.true_and],s,a⟩

theorem Active.nextVisit (h : Active x) {t : Nat} (v : visit x t) :
    run x (t+3) 4=(!(run x (t+1) 3)) ∧
      visit x (t+waitTime x t) ∧ ∀u,t<u → u<t+waitTime x t → ¬visit x u := by
  obtain ⟨⟨k,rfl⟩,q⟩ := (h.dates _).mp v
  have w := (h.always k).wait q
  simp only [←run_add] at w
  exact ⟨w.1,timing (visit x) (fun u=>run x u 5) (run x (69537*k+1) 3)
    (run x (69537*k+69537) 4) k h.dates w.2.1 w.2.2⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
