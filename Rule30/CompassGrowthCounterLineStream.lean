import Rule30.CompassGrowthCounterLineCode

/-!
Number visits from zero. At time t the output of the previous
transition is exactly the right input of the next one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line

abbrev Stream := Nat → Pins
def commands (f : Stream) : Nat → Nat → List Pins
  | _,0 => []
  | i,n+1 => f i::commands f (i+1) n

theorem length (f : Stream) (i n : Nat) : (commands f i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [commands,List.length_cons,ih]

def site (n t : Nat) := (13:Int)+105*↑n-↑t
def record (f : Stream) (n : Nat) (b : Bool) := seed (commands f 0 n) b
def read (f : Stream) (n : Nat) (b : Bool) (t : Nat) := run (record f n b) t (site n t)

variable (f : Stream) (n : Nat) (b : Bool)

theorem position {t : Nat} (h : t≤n) :
    point (8*n) (commands f t (n-t))=site n t := by
  rw [point,length]
  unfold Queue.Flare.terminal Queue.Flare.gate site
  omega

theorem zero : read f n b 0=b := by
  have a := loaded (commands f 0 n) b
  rw [value,station,length] at a
  change record f n b (site n 0)=b
  rw [←position f n (Nat.zero_le _),Nat.sub_zero]
  exact a

theorem continuation {t : Nat} (h : t≤n) :
    Ready (run (record f n b) t) (8*n) (commands f t (n-t)) := by
  induction t with
  | zero =>
    have a := placed (commands f 0 n) b
    rw [station,length] at a
    exact a
  | succ t ih =>
    have a := ih (by omega)
    rw [show n-t=n-(t+1)+1 by omega,commands] at a
    rw [run_add]
    exact a.next

theorem gate {t : Nat} (h : t<n) :
    let z := run (record f n b) t
    z (site n t-2)=(f t).low ∧ z (site n t-1)=(f t).high ∧
      read f n b (t+1)=(f t).apply (read f n b t) := by
  have a := continuation f n b (Nat.le_of_lt h)
  rw [show n-t=n-(t+1)+1 by omega,commands] at a
  obtain ⟨l,r⟩ := a.pins
  have d := a.written
  rw [value,value,shift,position f n h,←run_add] at d
  rw [position f n h] at l r
  have e : site n (t+1)=site n t-1 := by unfold site;omega
  rw [e,Int.sub_add_cancel] at d
  rw [e] at l r
  rw [show site n t-1-1=site n t-2 by omega] at l
  refine ⟨l,r,?_⟩
  rw [read,e]
  exact d

theorem closed :
    Stop.detector.eventually (record f n b) ↔ read f n b n=false := by
  have u : read f n b n=eval (commands f 0 n) b := by
    have g := (placed (commands f 0 n) b).flow.2
    rw [loaded,station,length] at g
    rw [read,show site n n=Queue.Flare.terminal (8*n) by
      unfold site Queue.Flare.terminal Queue.Flare.gate;omega]
    exact g
  rw [u]
  exact launch _ _

theorem quiet {t : Nat} (h : t≤n) : ¬Stop.detector.fires (run (record f n b) t) := by
  have d : t≤(commands f 0 n).length := by rw [length];exact h
  exact (placed _ _).safe (Nat.le_refl _) d

theorem timingAt (h : read f n b n=false) :
    Stop.detector.fires (run (record f n b) (209*n+26)) ∧
      ∀ t<209*n+26, ¬Stop.detector.fires (run (record f n b) t) := by
  have a := timing (commands f 0 n) b ((launch _ _).mp ((closed f n b).mpr h))
  rw [length] at a
  exact a

theorem intervene {t : Nat} (h : t≤n) (v : Bool) :
    let y := Growth.replace (run (record f n b) t) (site n t) v
    (∀ i,i≠site n t → y i=run (record f n b) t i) ∧
      run y (n-t) (Queue.Flare.terminal (8*n))=eval (commands f t (n-t)) v ∧
      (Stop.detector.eventually y ↔ eval (commands f t (n-t)) v=false) := by
  have a := (continuation f n b h).intervene (by rw [length];omega) v
  rw [position _ _ h,length] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
