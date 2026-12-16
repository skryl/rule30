import Rule30.MovingReelTrackProjection

/-!
Exact next-event property. No intervening tick is another strobe.
The tape operator is Team B's Track machine on the fixed word 01101.
-/
namespace Rule30.MovingReel.Track
open DoubleRelay.Bobbin.Weave (State)
open DoubleRelay.Bobbin.Track (thin emit)
open DoubleRelay.Bobbin

def Next (z : Row) (d : Nat) :=
  0<d ∧ d≤7 ∧ view (run z d)=(true,device.turn (read z)) ∧
    ∀i,0<i → i<d → strobe (run z i)=false

structure Executes (z : Row) (s : State) : Prop where
  origin : view z=(true,s)
  next : ∀ t,strobe (run z t)=true → ∃d,Next (run z t) d

def gap (b : Bool) (k : Nat) : Nat :=
  if b then (if k=0 then 2 else if k=2 then 3 else if k=5 then 5 else 1)
  else if k=0 then 7 else 4

def screen (b : Bool) (k : Nat) :=
  (ports b k).1=true → 0<gap b k ∧ gap b k≤7 ∧
    ports b ((k+gap b k)%11)=(true,device.turn (ports b k).2) ∧
    ∀i : Fin 8,0<i.val → i.val<gap b k → (ports b ((k+i.val)%11)).1=false

private theorem verified (b : Bool) (k : Fin 11) : screen b k.val := by
  unfold screen
  cases b <;> decide +revert +kernel

theorem simulate (b : Bool) : Executes (start b) (initial b) := by
  refine ⟨outset b,?_⟩
  intro t l
  have e := verified b ⟨t%11,by omega⟩
  have c := congrArg Prod.fst (snapshot b t)
  have f := congrArg Prod.snd (snapshot b t)
  obtain ⟨g,d,h,k⟩ := e (c.symm.trans l)
  dsimp only at g d h k
  refine ⟨_,g,d,?_,?_⟩
  · rw [←run_add,snapshot,show (t+gap b (t%11))%11=(t%11+gap b (t%11))%11 by omega,
      show read (run (start b) t)=_ from f]
    exact h
  intro i q r
  have p := congrArg Prod.fst (snapshot b (t+i))
  rw [show (t+i)%11=(t%11+i)%11 by omega] at p
  rw [←run_add]
  exact p.trans (k ⟨i,by omega⟩ q r)

theorem generated (n : Nat) (b : Bool) :
    Executes (run (seed n b) (entry n)) (initial b) := by
  rw [ready];exact simulate _

variable {z : Row} {s : State} {d : Nat}

theorem Next.halve (h : Next z d) (l : z 9=false) :
    read (run z d)=(decide ((read z).2.length%2=1),thin (read z).2) := by
  have f := congrArg Prod.snd h.2.2.1
  change read (run z d)=device.turn (z 9,(read z).2) at f
  rw [f,l]
  exact DoubleRelay.Bobbin.Track.halve _ _

theorem Next.substitute (h : Next z d) (l : z 9=true) :
    read (run z d)=(decide ((read z).2.length%2=0),
      (thin (read z).2.tail).flatMap (emit program)) := by
  have f := congrArg Prod.snd h.2.2.1
  change read (run z d)=device.turn (z 9,(read z).2) at f
  rw [f,l]
  exact DoubleRelay.Bobbin.Track.substitute _ _

inductive Seen (z : Row) : Nat → Nat → Prop
  | zero : Seen z 0 0
  | later {k t d : Nat} : Seen z k t → Next (run z t) d → Seen z (k+1) (t+d)

theorem Seen.exact (h : Executes z s) {k t : Nat} (p : Seen z k t) :
    k≤t ∧ t≤7*k ∧ view (run z t)=(true,device.state s k) := by
  induction p with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,h.origin⟩
  | @later k t d _ q ih =>
    have f := congrArg Prod.snd ih.2.2
    refine ⟨by have := q.1;omega,by have := q.2.1;omega,?_⟩
    rw [run_add,q.2.2.1,show read (run z t)=_ from f,Weave.Machine.state]

theorem Executes.forever (h : Executes z s) (k : Nat) : ∃t,Seen z k t := by
  induction k with
  | zero => exact ⟨0,.zero⟩
  | succ k ih =>
    obtain ⟨t,p⟩ := ih
    obtain ⟨d,q⟩ := h.next t (congrArg Prod.fst (p.exact h).2.2)
    exact ⟨t+d,.later p q⟩

theorem Executes.cyclic (h : Executes z s) (k : Nat) :
    ∃t,Seen z k t ∧ strobe (run z t)=true ∧
      iterateSource CTS.next (DoubleRelay.Bobbin.Weave.start device.compile s) (DoubleRelay.Bobbin.Weave.clock device.compile s k)=
        DoubleRelay.Bobbin.Weave.start device.compile (read (run z t)) := by
  obtain ⟨t,p⟩ := h.forever k
  have e := (p.exact h).2.2
  refine ⟨_,p,congrArg Prod.fst e,?_⟩
  rw [Weave.Machine.reached,show read (run z t)=device.state s k from congrArg Prod.snd e]

end Rule30.MovingReel.Track
