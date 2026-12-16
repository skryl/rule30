import Rule30.PentaTollSwiftRun

/-! Override only the bit at site 220, 344 ticks before a new
slot. At an open turn this controls the normalized register exactly.
The unread western half is unchanged, including for an infinite
sequence of uses. The intervening evolution is ordinary Rule 30. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
open Rule30.Two.Feedback hiding period
open Five (Held)
open Holly.Home (period)
open Routing.Op (LeftEq)
open Chart (Pair)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def put (x : Row) (i : Int) (b : Bool) : Row := fun j => if j=i then b else x j

variable {x y : Row} {q : Bool} {t : Nat}

theorem left (e : LeftEq x y) (h : ∀t,t<149 → ∀j : Nat,j<2 →
    Ruler.frame x t j=Ruler.frame y t j) (a : t≤149) :
    LeftEq (Ruler.frame x t) (Ruler.frame y t) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact e
  | succ t ih =>
    intro i u
    have f (j : Int) (l : j<2) : Ruler.frame x t j=Ruler.frame y t j := by
      by_cases g : j<0
      · exact ih (by omega) _ g
      rw [←show (j.toNat:Int)=j by omega]
      exact h t (by omega) _ (by omega)
    rw [Ruler.add,Ruler.add y,Rotor.tick,Rotor.tick,
      f _ (by omega),f _ (by omega),f _ (by omega)]

def change (x : Row) (b : Bool) := put (Ruler.frame x 87) 279 b

theorem word (h : Eye.Set x q) (b : Bool) :
    Packet.Has (change x b) 0 280 (Eye.product q b) := by
  have a : Packet.Has (Ruler.frame x 87) 0 279 (Eye.center q) := by
    rw [←(Eye.schedule q).1,Ruler.add]
    exact (Eye.reach (Holly.Home.Nine.Edge.begin h.waited) (Eye.prior q)).1
  have g : Packet.Has (change x b) 0 279 (Eye.center q) := by
    intro i l
    rw [change,put,if_neg (by omega)]
    exact a i l
  apply g.append (m:=1)
  intro i l
  rw [show i=0 by omega,change,put,if_pos (by decide)]
  cases b <;> rfl

theorem switch (h : Eye.Sent x q y) (b : Bool) :
    LeftEq (Ruler.frame (change (Eye.sample x) b) 149) y ∧
    Packet.Has (Ruler.frame (change (Eye.sample x) b) 149) 0 24 (Eye.message q b) := by
  have w := (Holly.Home.Nine.Edge.begin (word h.set b)).advance (Eye.post q b)
  refine ⟨?_,w.1⟩
  have z := h.receive.1
  rw [Eye.port,show 236=87+149 by decide,Ruler.add] at z
  apply LeftEq.trans _ z
  apply left _ _ (Nat.le_refl 149)
  · intro i l
    rw [change,put,if_neg (by omega)]
  intro t l j g
  have a := w.2 t l j g
  have d := h.set.pairs (t:=87+t) (by omega) j g
  rw [Int.zero_add] at d
  rw [Ruler.add] at d
  exact (a.trans (Eye.later q b ⟨t,l⟩ ⟨j,g⟩)).trans d.symm

def launch (x : Row) := Holly.Home.start (drift (run x period) 10270 (-4740))
def write (x : Row) (b : Bool) := put (run x 138730) 220 b

theorem view (x : Row) (b : Bool) :
    change (Eye.sample (launch x)) b=Fir.view (write x b) (-59) := by
  funext j
  rw [change,put,Eye.sample,Holly.Home.frameView,←Ruler.add,Ruler.frame,
    launch,Holly.Home.start,Fir.view_run,←run_add,drift,Fir.view_run,←run_add,
    ←run_add,Fir.view,Fir.view,Fir.view,write,put]
  by_cases e : j=279
  · subst j;rw [if_pos rfl,if_pos (by decide)]
  rw [if_neg e,if_neg (by omega)]
  unfold Holly.Home.rail Holly.Home.date period
  congr 1 <;> omega

theorem restored (h : Eye.Sent (launch x) q (Eye.endTape y)) (b : Bool) :
    Held (run (write x b) 344) y (Eye.state q b) := by
  obtain ⟨a,d⟩ := switch h b
  have v := Eye.normalize a d
  have e : Recurrent.frame (Ruler.frame (change (Eye.sample (launch x)) b) 149) 15=
      run (write x b) 344 := by
    rw [view,frame]
    have z : Ruler.frame (Fir.view (write x b) (-59)) 149=drift (write x b) 149 90 := by
      funext i
      rw [Ruler.frame,Fir.view_run,Fir.view,coordinate]
      congr 1;omega
    rw [z,more,show (90:Int)+ -6*↑(15:Nat)=0 by decide,origin]
  rwa [e] at v

variable {c : Rule} {a : Pair}

theorem sent (h : Held x (c.load y) (Eye.state a.1 a.2)) (l : c.admit=true) :
    Eye.Sent (launch x) (c.next a) (Eye.endTape y) := by
  rw [←c.act.enter a] at h
  have p : Carries c.first (c.act.first.addr a) (c.act.second.addr a) :=
    c.act.first.carries c.act.second.addr a
  have g : Held (run x period) (c.mid y) (c.act.second.addr a) := p.round h
  have d : Carries c.second (c.act.second.addr a) (c.dest a) := c.act.second.carries c.dest a
  rw [Rule.mid,if_pos l] at g
  have r := egress (y:=Eye.flight y) (d (y:=gate (Eye.flight y)) g)
  rw [more,Rule.dest,if_pos l] at r
  exact Eye.Boarding.takeoff r

def next (x : Row) (c : Rule) (b : Bool) :=
  if c.admit then run (write x b) 344 else run x length

theorem step (h : Held x (c.load y) (Eye.state a.1 a.2)) (b : Bool) :
    Held (next x c b) y (Eye.state (c.next a) (c.admit && b)) := by
  by_cases l : c.admit=true
  · rw [next,if_pos l,l,Bool.true_and]
    exact restored (sent (a:=a) (c:=c) h l) _
  have r := (Rule.effect (p:=a) (c:=c) h).restored
  rw [next,if_neg l,Bool.eq_false_iff.mpr l,Bool.false_and]
  rw [Bool.eq_false_iff.mpr l] at r
  exact r

end Rule30.Penta.Toll.Swift.Port
