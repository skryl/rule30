import Rule30.DoubleStored
import Rule30.DoubleScheduleMaskBounds

/-!
An isolated pair of exact zero dates, with data encoded independently
in the table. At the first report the entire right half-line depends
only on the phase, the table and which counter reached zero first.
-/
namespace Rule30.Double.Route
open Rotor.Front.Pair.Compass.Switch (Strip)
open Mask

def counters (a : Fin 16) (i j : Int) : State := ⟨a,30*i,16*j⟩

/-- These four conditions isolate both zero crossings. -/
def Ready (m : Table) (a : Fin 16) : Prop :=
  a≠0 ∧ State.up a≠0 ∧ m a=true ∧ m (State.up a)=false

variable {m : Table} {a : Fin 16}

theorem Ready.dates (p : Ready m a) (i j t : Int) :
    ((atTime m (counters a i j) t).b=0 ↔ t=32*i) ∧
    ((atTime m (counters a i j) t).c=0 ↔ t=32*j) := by
  let s := counters a i j
  have f : (atTime m s (32*i-1)).b≠0 ∧ (atTime m s (32*i)).b=0 ∧
      (atTime m s (32*i+1)).b≠0 := by
    rw [atTime_pred,atTime_succ,atTime_block]
    simp [s,counters,prev,Mask.step,State.next,State.prev,p.1,p.2.1]
  have e : (atTime m s (32*j-1)).c≠0 ∧ (atTime m s (32*j)).c=0 ∧
      (atTime m s (32*j+1)).c≠0 := by
    rw [atTime_pred,atTime_succ,atTime_block]
    have u : (30*i-30*j)%2=0 := by omega
    have v : (30*i-30*j+1)%2=1 := by omega
    simp [s,counters,prev,Mask.step,State.next,State.prev,State.p,
      p.1,p.2.1,p.2.2.1,p.2.2.2,u,v]
  simp only [ne_eq,(c_interval m s).2] at e
  simp only [ne_eq,(b_interval m s).2] at f
  change ((atTime m s t).b=0 ↔ t=32*i) ∧ ((atTime m s t).c=0 ↔ t=32*j)
  rw [(b_interval m s).2,(c_interval m s).2]
  omega

theorem Ready.first_date (p : Ready m a) (i j : Int) :
    first m (counters a i j)=32*min i j := by
  have nz (t : Int) : (atTime m (counters a i j) t).tag≠0 ↔
      t=32*i ∨ t=32*j := by
    simp only [ne_eq,State.tag_eq_zero,(p.dates i j t).1,(p.dates i j t).2]
    omega
  have f := (nz _).mp (first_active m (counters a i j))
  have u := bounds ((nz (32*i)).mpr (Or.inl rfl))
  have v := bounds ((nz (32*j)).mpr (Or.inr rfl))
  omega

/-- The ordinary installation advanced to the first report. -/
def here (m : Table) (a : Fin 16) (i j : Int) :=
  install m (counters a (i-min i j) (j-min i j))

theorem reach (m : Table) (a : Fin 16) (i j : Nat) :
    run (install m (counters a i j)) (2048*min i j)=here m a i j := by
  rw [install,show 2048*min i j=64*(32*min i j) by omega,Compiler.launch,
    show (↑(32*min i j:Nat):Int)=32*min (i:Int) j by omega,atTime_block,here,install]
  simp only [counters,Int.mul_sub]

def tag (i j : Int) : Fin 4 :=
  if i<j then 1 else if j<i then 2 else 3

theorem tag_active (i j : Int) : tag i j≠0 := by
  unfold tag
  split <;> first | decide | (split <;> decide)

def panel (m : Table) (a : Fin 16) := (adjust m ⟨a,false,false⟩).code

theorem port (m : Table) (a : Fin 16) (i j : Int) :
    Mask.code m (counters a i j)=panel m a := by
  have u : (counters a i j).p=false := by simp [State.p,counters];omega
  have v : (counters a i j).q=false := by simp [State.q,counters];omega
  rw [Mask.code,Mask.port,State.port,u,v]
  rfl

theorem Ready.position (p : Ready m a) (i j : Int) :
    (stored m).position m (counters a (i-min i j) (j-min i j))=208 := by
  rw [Compiler.position,Compiler.origin,p.first_date]
  change 80+↑(0:Nat)-64*(32*min (i-min i j) (j-min i j)-↑(2:Nat))=(208:Int)
  omega

theorem Ready.controller (p : Ready m a) (i j : Int) :
    Strip (here m a i j) 208 (panel m a) := by
  have h := (stored m).controller m (counters a (i-min i j) (j-min i j))
  rw [p.position,port] at h
  exact h

private theorem write_shift (x : Nat) {a b : Nat → Bool} (j k n : Nat)
    (h : ∀ r<n, a (j+r)=b (k+r)) : Pulse.write x a j n=Pulse.write x b k n := by
  induction n generalizing j k with
  | zero => rfl
  | succ n ih =>
    rw [Pulse.write,Pulse.write,ih (j+1) (k+1)
      (fun r l => by rw [Nat.add_assoc,Nat.add_assoc];exact h _ (by omega)),
      show a j=b k from h 0 (by omega)]

private theorem compact (x n : Nat) (g : Nat → Fin 4) :
    Pulse.path x (80+64*n) (Pulse.sample n g) (64*n)=Pulse.program x 0 (fun _ => g n) := by
  rw [Pulse.path,show 80+64*n-64*n=80 by omega]
  apply write_shift
  intro r _
  rw [Nat.zero_add]
  by_cases h : r<64
  · rw [Pulse.sample_at g (Nat.le_refl n) h,Pulse.sample,
      show r/64=0 by omega,Nat.mod_eq_of_lt h,if_pos (by decide)]
  rw [Pulse.sample,Pulse.sample,if_neg (by omega),if_neg (by omega)]

/-- The right half-line at the first event depends only on the
initial panel and the type of this event, even if more events follow. -/
theorem first_strip (m : Table) (s : State) (h : first m s=0) :
    Strip (install m s) 0
      (Pulse.loaded m ((stored m).start m s) 0 (fun _ => ⟨s.tag,s.tag_lt_four⟩)) := by
  have a := span_eq m s
  rw [install,Compiler.install,show 64* -last m s= -↑(64*span m s:Nat) by omega]
  obtain ⟨q,e⟩ := world.strip ((stored m).terminal m s) (-↑(64*span m s:Nat)) 0
  have f := Pulse.read_path (Pulse.prefix m ((stored m).start m s)) (span m s) (tags m s)
    (by show 64*span m s<80+64*span m s;omega) (world.back e)
  have b : tags m s (span m s)=⟨s.tag,s.tag_lt_four⟩ := by
    apply Fin.ext
    simp only [tags,show last m s-↑(span m s)=0 by omega,atTime_zero]
  rw [compact,b] at f
  rwa [f] at e

private theorem start (p : Ready m a) (i j : Int) :
    (stored m).start m (counters a (i-min i j) (j-min i j))=power 1840 (panel m a) := by
  let s := counters a (i-min i j) (j-min i j)
  have h : first m s=0 := by unfold s;rw [p.first_date];omega
  change power 1968 (Mask.code m (atTime m s (first m s-↑(2:Nat))))=_
  rw [h,show 1968=64*2+1840 by decide,power_plus,
    power_sweep (64*2),code_steps,← atTime_nat,atTime_add,
    show (0:Int)-↑(2:Nat)+↑(2:Nat)=0 by omega,atTime_zero,port]

theorem Ready.strip (p : Ready m a) (i j : Int) : Strip (here m a i j) 0
    (Pulse.loaded m (power 1840 (panel m a)) 0 (fun _ => tag i j)) := by
  let s := counters a (i-min i j) (j-min i j)
  have g : (⟨s.tag,s.tag_lt_four⟩ : Fin 4)=tag i j := by
    apply Fin.ext
    simp only [s,counters,State.tag,tag]
    repeat' split
    all_goals first | omega | decide
  have h := first_strip m s (by unfold s;rw [p.first_date];omega)
  rw [g] at h
  unfold s at h
  rw [start p] at h
  exact h

def table (w : Bool) : Table := fun i => (25190+w.toNat).testBit i.val

theorem field (w : Bool) : table w 0=w := by cases w <;> decide

theorem single : ∀ i : Fin 16, i≠0 → table false i=table true i := by decide

theorem ready (w : Bool) : Ready (table w) 2 := by
  unfold Ready
  cases w <;> decide

def arrival (w : Bool) := here (table w) 2

theorem arrives (w : Bool) (i j : Nat) :
    run (install (table w) (State.pulse i j)) (2048*min i j)=arrival w i j :=
  reach (table w) 2 i j

theorem panel_eq (w : Bool) : panel (table w) 2=134538217 := by
  cases w <;> decide +kernel

theorem controller (w : Bool) (i j : Int) : Strip (arrival w i j) 208 134538217 := by
  have h := (ready w).controller i j
  rw [panel_eq] at h
  exact h

set_option maxRecDepth 5000 in
private theorem backward : power 1840 134538217=136167650 := by decide +kernel

def packet (w : Bool) (t : Fin 4) := Pulse.loaded (table w) 136167650 0 (fun _ => t)

theorem strip (w : Bool) (i j : Int) : Strip (arrival w i j) 0 (packet w (tag i j)) := by
  have h := (ready w).strip i j
  rw [panel_eq,backward] at h
  exact h

end Rule30.Double.Route
