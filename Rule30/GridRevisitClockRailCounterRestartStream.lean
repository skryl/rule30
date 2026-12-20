import Rule30.GridRevisitClockRailCounterRestartScript
import Rule30.BobbinRelayRailTwinStageRenewStock

/-!
Infinite supply for arithmetic with repeated live tests. Each
continuation is compiled from the remaining instruction stream.
No future branch bits, counter values or termination date are
arguments to the compiler. The common-period theorem uses the
return of an entire suffix after one command period.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart.Stream
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

abbrev Program := Nat → Op

variable {x y : Tape} {n : Nat} {f g : Program} {a : Bool} {j k : Nat}

theorem guardLocal (b u : Bool) (h : ∀i<n,x i=y i) :
    ∀i<n+908, Guard.order b u x i=Guard.order b u y i := by
  have r := Flip.Reset.joinLocal (Zero.Cycle.undo h (train pulse [] (Guard.spend u)))
    minus 713
  have t := Flip.Reset.joinLocal (Zero.Cycle.undo r (train pulse [] 9))
    (Guard.bits b).testBit 195
  exact fun i hi => t i (by omega)

theorem chargeLocal (p : Bool) (h : ∀i<n,x i=y i) :
    ∀i<n+713,room p x i=room p y i :=
  fun i hi => Flip.Reset.joinLocal (Zero.Cycle.undo h (train pulse [] 33)) (word p) 713 i (by omega)

theorem localSlot (o : Op) (h : ∀i<n,x i=y i) :
    ∀i<n+o.width,o.slot x i=o.slot y i := by
  cases o with
  | add p => exact chargeLocal p h
  | test p => exact fun i hi => Flip.Reset.joinLocal (chargeLocal p h) fork.testBit 11 i (by simp only [Op.width] at hi;omega)
  | basic c => exact guardLocal c.1 false (guardLocal c.2 true h)

def finite (f : Program) (j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | r+1 => (f j).slot (finite f (j+1) r)

def stock (f : Program) (j : Nat) : Tape := fun i => finite f j (i+1) i

theorem wide (o : Op) : 0<o.width := by cases o <;> simp [Op.width]

theorem stable (f : Program) (j d m i : Nat) (l : i<d) (h : d≤m) :
    finite f j d i=finite f j m i := by
  induction d generalizing m i j with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      have z := wide (f j)
      exact localSlot (f j) (n:=d) (fun r hr => ih _ _ _ hr (by omega)) _ (by omega)

theorem expose (f : Program) (j : Nat) :
    stock f j=(f j).slot (stock f (j+1)) := by
  funext i
  have z := wide (f j)
  change finite f j (i+1) i=_
  exact localSlot (f j) (n:=i) (fun r hr =>
    (stable f (j+1) (r+1) i r (by omega) hr).symm) i (by omega)

theorem equal (h : ∀i,f (j+i)=g (k+i)) : stock f j=stock g k := by
  have eq (d : Nat) : finite f j d=finite g k d := by
    induction d generalizing j k with
    | zero => rfl
    | succ d ih =>
      have z := ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc];exact h _)
      rw [finite,finite,z,show f j=g k from h 0]
  funext i
  exact congrFun (eq (i+1)) i

def source (f : Program) (a : Bool) :=
  Rec.concat (fun i => if i=2 then a else false) 3 (Renew.adapter .keep (stock f 0))

def value (f : Program) (a : Bool) : Nat → State
  | 0 => (0,a)
  | j+1 => (f j).eval (value f a j)

def safe (f : Program) (a : Bool) (j : Nat) :=
  ∀r,r<j → (f r).ok (value f a r)

def ray (f : Program) : Nat → Nat
  | 0 => 22
  | j+1 => ray f j+(f j).width

def time (f : Program) : Nat → Nat
  | 0 => 4
  | j+1 => time f j+(f j).ticks

theorem loop (h : safe f a j) :
    Restart.At (steps (source f a) (time f j)) (ray f j) (value f a j) (stock f j) := by
  induction j with
  | zero =>
    have d : drop (source f a) (2+1)=Renew.adapter .keep (stock f 0) := Rec.tail _ _ _
    obtain ⟨u,v⟩ := Renew.release (by decide) d
    rw [show source f a 2=a by rfl] at u
    exact ⟨by simp [ray],u,v⟩
  | succ j ih =>
    have q := ih fun r l => h r (by omega)
    rw [expose f j] at q
    rw [ray,time,value,steps_add]
    exact perform q (h j (by omega))

theorem advances (f : Program) (j k : Nat) (l : j<k) :
    ray f j<ray f k ∧ time f j<time f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have d := wide (f k)
    have d' : 0<(f k).ticks := by cases f k <;> simp [Op.ticks]
    simp only [ray,time]
    by_cases u : j=k
    · subst j;omega
    have z := ih (by omega)
    omega

theorem common (l : j<k) (h : safe f a k) (period : ∀i,f (k+i)=f (j+i)) :
    ∃m p,0<p ∧ ∀b,Repeats (source f b) m p := by
  have d := (loop h).2.2
  have e := (loop (j:=j) (a:=a) (f:=f) (fun r u => h r (by omega))).2.2
  obtain ⟨v,t⟩ := advances f j k l
  rw [equal period,←e,show ray f k=ray f j+(ray f k-ray f j) by omega] at d
  obtain ⟨m,p,u,_,q⟩ := Renew.periodic (by omega : time f j≤time f k) (by omega) d
  refine ⟨m+3,p,u,?_⟩
  intro b i hi
  have z (s : Nat) (hs : 3≤s) : source f b s=source f a s := by
    rw [source,source,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]
  rw [z i (by omega),z (i+p) (by omega),q i (by omega)]

theorem cells (h : safe f a j) (p : Bool) (q : f j=Op.test p) :
    let y := Rule30.run (row (source f a)) (time f j+1)
    let s := (↑(time f j+1:Nat):Int)-↑(ray f j)
    let b := bit (value f a j).1
    y s=b ∧ y (s-1)=b := by
  have d := loop h
  rw [expose f j,q] at d
  obtain ⟨u,v⟩ := contact d.2.1 (s:=room p (stock f (j+1))) d.2.2
  rw [←steps_add,←run_eq] at u v
  dsimp only [atTime,Cascade.frame] at u v ⊢
  rw [Int.zero_add] at u v
  rw [show (↑(time f j+1:Nat):Int)-↑(ray f j)-1=↑(time f j+1:Nat)-↑(ray f j+1:Nat) by omega]
  exact ⟨u,v⟩

end Rule30.Grid.Revisit.ClockRail.Machine.Restart.Stream
