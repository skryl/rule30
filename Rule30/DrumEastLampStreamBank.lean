import Rule30.DrumEastLampStreamWest

/-! An arbitrary number of literal inputs coexist on a single initial
row. The sign needed on each arrival is computed from earlier commands
alone. A fixed five-command choice cancels it inside Rule 30. -/
namespace Rule30.DrumEast.Lamp.Stream
open DrumMirror.Rail (code shift)
open Roll (plain)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def prior (p : Program) (j : Nat) := plain 225++tape p 0 j

def scheduled (m : Mode) (qs : List Nat) (b : Bool) :=
  feed m (xor b (sign qs)) (sign qs)

def prepare (qs : List Nat) (b : Bool) :=
  Action.supply (xor b (sign qs)) (sign qs)

def build (m : Mode) (s : Nat → Bool) (w : Nat → Nat) : Nat → List Nat
  | 0 => plain 225
  | j+1 =>
    let qs := build m s w j
    qs++slot (scheduled m qs (s j),w j)

def compile (m : Mode) (s : Nat → Bool) (w : Nat → Nat) : Program :=
  fun j => (scheduled m (build m s w j) (s j),w j)

def bank (s : Nat → Bool) (w : Nat → Nat) := compile .copy s w

def finite (s : Nat → Bool) (w : Nat → Nat) (n : Nat) : Program :=
  fun j => if j<n then bank s w j else (.gate 12,0)

def point (p : Program) (j : Nat) : Int := -1-57*((phase p j:Int)+110)

def Prepared (p : Program) (j : Nat) (d : Bool) :=
  (p j).1=prepare (prior p j) d

theorem priorNext (p : Program) (j : Nat) :
    prior p (j+1)=prior p j++slot (p j) := by
  rw [prior,prior,splitTape p 0 j 1,Nat.zero_add,tape,tape,List.append_nil,List.append_assoc]

theorem priorLength (p : Program) (j : Nat) : (prior p j).length=3*phase p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [priorNext,slot,List.length_append,List.length_append,ih,count,Gate.waitFor,waitLength,phase]
    omega

theorem strip (p : Program) (a b : Bool) (tail : Row) (j : Nat) {m : Mode} {c f : Bool}
    (e : (p j).1=feed m c f) :
    ∀i,source (prior p j)≤i → i<0 → base p a b tail i=code (prior p j++left c) i := by
  intro i lo hi
  have t := (installed p a b tail (j+1)).tape
  change DrumMirror.Rail.Tape _ (prior p (j+1)) at t
  rw [priorNext,slot,e,feedCode,List.append_assoc,← List.append_assoc] at t
  let qs := prior p j
  let ys := after m f++Gate.waitFor (p j).2
  have lim : -(19*(qs++left c).length:Int)≤source qs := by
    rw [List.length_append,show (left c).length=330 by rfl,source]
    omega
  have u := t i (by rw [List.length_append];unfold qs at *;omega) hi
  exact u.trans (DrumMirror.Rail.Infinite.fixed (qs++left c) ys i (Int.le_trans lim lo) hi)

private theorem supplyStrip (p : Program) (a b : Bool) (tail : Row) (j : Nat) {c f : Bool}
    (e : (p j).1=.supply c f) :
    ∀i,source (prior p j)≤i → i<0 → base p a b tail i=code (prior p j++left c) i :=
  strip p a b tail j (m:=.copy) (c:=c) (f:=f) e

theorem encoded (p : Program) (a b : Bool) (tail : Row) (j : Nat) {m : Mode} {c f : Bool}
    (e : (p j).1=feed m c f) :
    row p a b tail (point p j)=xor c (sign (prior p j)) := by
  rw [row,shift,show point p j- -12=source (prior p j) by
    rw [point,source,priorLength];omega]
  exact (strip p a b tail j e _ (Int.le_refl _) (by unfold source;omega)).trans (sourceBit _ c)

theorem calibrated {p : Program} {j : Nat} {d : Bool} (h : Prepared p j d)
    (a b : Bool) (tail : Row) :
    let x := row p a b tail
    let k := phase p j+110
    x (point p j)=d ∧ Penta.Tern.pin x k=xor d (sign (prior p j)) ∧
    cell x (k+83) 517=d ∧ cell x (k+110) 518=d ∧
    Penta.Tern.pin x (phase p (j+1)+15)=(state p a b j).2 ∧
    Penta.Tern.pin x (phase p (j+2)+15)=d ∧ Penta.Tern.lamp x (phase p (j+2)+17)=d := by
  unfold Prepared prepare at h
  have z := encoded p a b tail j (m:=.copy) (c:=xor d (sign (prior p j))) (f:=sign (prior p j)) h
  have g := fresh p a b tail j h
  have q : (state p a b (j+2)).1=effect (p j).1 (state p a b j).1 (state p a b j).2 :=
    rfl
  rw [h,effect] at q
  have cancel (x y : Bool) : xor (xor x y) y=x := by cases x <;> cases y <;> rfl
  dsimp only at g
  rw [cancel] at z g q
  exact ⟨z,g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2,(lamp p a b tail (j+2)).trans q⟩

variable (s : Nat → Bool) (w : Nat → Nat)

theorem priorCompiled (m : Mode) (j : Nat) : prior (compile m s w) j=build m s w j := by
  induction j with
  | zero => simp [build,prior,tape]
  | succ j ih => rw [priorNext,ih,build];rfl

theorem priorBank (j : Nat) : prior (bank s w) j=build .copy s w j :=
  priorCompiled s w .copy j

theorem ready (j : Nat) : Prepared (bank s w) j (s j) := by
  rw [Prepared,priorBank]
  rfl

theorem firstN (n j : Nat) (h : j<n) : Prepared (finite s w n) j (s j) := by
  have eq (i : Nat) (hi : i<n) : finite s w n i=bank s w i := if_pos hi
  have pre (i : Nat) (hi : i≤n) : prior (finite s w n) i=prior (bank s w) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [priorNext,priorNext,ih (by omega),eq _ (by omega)]
  rw [Prepared,pre j (by omega),eq j h]
  exact ready s w j

theorem recurring (n : Nat) (a b : Bool) (tail : Row) :
    eventuallyRepeats (row (finite s w n) a b tail) := by
  apply periodic _ _ _ _ n 1 (by decide)
  intro i l
  rw [finite,finite,if_neg (by omega),if_neg (by omega)]

theorem literal (a b : Bool) (tail : Row) (j : Nat) :
    let p := bank s w
    let x := row p a b tail
    x (point p j)=s j ∧ Penta.Tern.pin x (phase p (j+2)+15)=s j ∧
    Penta.Tern.lamp x (phase p (j+2)+17)=s j := by
  have e := calibrated (ready s w j) a b tail
  exact ⟨e.1,e.2.2.2.2.2⟩

/-! The initial coordinates do not depend on the payload. With zero
pauses they are −10546 − 12540j. -/
def clock (w : Nat → Nat) : Nat → Nat
  | 0 => 185
  | j+1 => clock w j+220+100*w j

def siteOf (w : Nat → Nat) (j : Nat) := -1-57*(clock w j:Int)

theorem programDates (m : Mode) (j : Nat) : phase (compile m s w) j+110=clock w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [phase,clock,show (compile m s w j).2=w j by rfl]
    omega

theorem dates (j : Nat) : phase (bank s w) j+110=clock w j :=
  programDates s w .copy j

theorem coordinates (j : Nat) : point (bank s w) j=siteOf w j := by
  rw [point,siteOf,← dates s]
  omega

theorem spacing (j : Nat) :
    siteOf (fun _ => 0) j= -10546-12540*(j:Int) := by
  have l : clock (fun _ => 0) j=185+220*j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [clock,ih];omega
  rw [siteOf,l]
  omega

theorem common (r : Nat → Bool) (j : Nat) (same : ∀i,i<j → s i=r i) :
    prior (bank s w) j=prior (bank r w) j := by
  rw [priorBank,priorBank]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [build,build,ih (fun i l => same i (by omega)),same j (by omega)]

/-- Helper cells further west may change. All cells east of the
selected input agree, even when the later messages are different. -/
theorem firstDifference (r : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)
    (same : ∀i,i<j → s i=r i) (diff : s j≠r j) :
    Rightmost (row (bank s w) a b tail) (row (bank r w) a b tail) (siteOf w j) := by
  constructor
  · have p := (literal s w a b tail j).1
    have q := (literal r w a b tail j).1
    rw [coordinates] at p q
    rwa [p,q]
  intro i hi
  rw [row,row,shift,shift]
  by_cases neg : i- -12<0
  · have z := common s w r j same
    have hs := ready s w j
    have hr := ready r w j
    unfold Prepared prepare at hs hr
    have lo : source (prior (bank s w) j)<i- -12 := by
      rw [source,priorLength]
      rw [siteOf,← dates s] at hi
      omega
    rw [supplyStrip _ a b tail j hs _ (by omega) neg,
      supplyStrip _ a b tail j hr _ (by rw [← z];omega) neg,← z]
    exact eastOfSource _ _ _ _ lo neg
  rw [base,base,if_neg neg,if_neg neg]

/-- The final physical input pin is sensitive to a single flip of the
initial cell, even with all helper cells frozen. -/
theorem sourceTest (x : Row) (j : Nat) :
    Penta.Tern.pin (Recurrent.toggle x (siteOf w j)) (clock w j)≠
      Penta.Tern.pin x (clock w j) := by
  have d : Rightmost (Recurrent.toggle x (siteOf w j)) x (siteOf w j) := by
    constructor
    · simp [Recurrent.toggle]
    intro i hi
    rw [Recurrent.toggle,if_neg (by omega)]
  have e := (d.after (39*clock w j)).1
  rw [show siteOf w j+↑(39*clock w j:Nat)= -1-18*(clock w j:Int) by unfold siteOf;omega] at e
  exact e

/-- Flip only the receiving pin. The sign correction is unchanged,
so the eastern port and the returning pin both change. -/
theorem pinTest (a b : Bool) (tail : Row) (j : Nat) :
    let p := bank s w
    let x := row p a b tail
    let k := phase p j+110
    let y := changed x k (!(Penta.Tern.pin x k))
    run y 3237 (-12-18*((phase p j:Int)+193)+517)=(!s j) ∧
    laterPin y k (phase p (j+1)+15)=(state p a b j).2 ∧
    laterPin y k (phase p (j+2)+15)=(!s j) := by
  have h := ready s w j
  unfold Prepared prepare at h
  dsimp only
  rw [inputPin _ _ _ _ _ h]
  have e := diagnostic _ a b tail j h (!(xor (s j) (sign (prior (bank s w) j))))
  dsimp only at e
  rw [show ∀x y : Bool,xor (!(xor x y)) y=(!x) by decide] at e
  exact e

theorem finiteBank (n : Nat) (a b : Bool) (tail : Row) :
    let p := finite s w n
    let x := row p a b tail
    eventuallyRepeats x ∧ ∀ j,j<n →
      x (siteOf w j)=s j ∧ Penta.Tern.pin x (phase p (j+2)+15)=s j ∧
      Penta.Tern.lamp x (phase p (j+2)+17)=s j := by
  refine ⟨recurring s w n a b tail,?_⟩
  intro j l
  have t : phase (finite s w n) j=phase (bank s w) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [phase,phase,ih (by omega),show finite s w n j=bank s w j by
        rw [finite,if_pos (by omega)]]
  have e := calibrated (firstN s w n j l) a b tail
  have d := e.1
  rw [show point (finite s w n) j=siteOf w j by
    rw [← coordinates s,point,point,t]] at d
  exact ⟨d,e.2.2.2.2.2⟩

/-! A second choice of the final five commands combines each new
physical input with the two old records. For any fixed control stream
the state of both initial records remains recoverable at every slot. -/
def controlled (s : Nat → Bool) (w : Nat → Nat) := compile .front s w

def switch (d : Bool) (x : Bool × Bool) := (x.2,xor x.1 (x.2 && d))

theorem switchInjective (d : Bool) (x y : Bool × Bool) : switch d x=switch d y ↔ x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨u,v⟩ := y
  simp only [switch,Prod.mk.injEq]
  constructor
  · rintro ⟨r,l⟩
    rw [r] at l
    exact ⟨Bool.xor_left_inj.mp l,r⟩
  rintro ⟨r,l⟩
  rw [r,l]
  exact ⟨rfl,rfl⟩

theorem configured (j : Nat) :
    let p := controlled s w
    let f := sign (prior p j)
    (p j).1=feed .front (xor (s j) f) f := by
  dsimp only [controlled]
  rw [priorCompiled]
  rfl

theorem recurrence (a b : Bool) (j : Nat) :
    let p := controlled s w
    state p a b (j+1)=switch (s j) (state p a b j) := by
  dsimp only
  rw [state,configured,show ∀c f,feed .front c f=.controlled c f by intros;rfl,effect,switch]
  rw [show ∀x y : Bool,xor (xor x y) y=x by decide]

theorem preserved (a b u v : Bool) (j : Nat) :
    let p := controlled s w
    state p a b j=state p u v j ↔ (a,b)=(u,v) := by
  dsimp only
  induction j with
  | zero => rfl
  | succ j ih => rw [recurrence,recurrence,switchInjective,ih]

theorem mixed (a b : Bool) (tail : Row) (j : Nat) :
    let p := controlled s w
    let x := row p a b tail
    let d := x (siteOf w j)
    let k := phase p j
    let v := xor (Penta.Tern.lamp x (k+17)) ((state p a b j).2 && d)
    d=s j ∧ Penta.Tern.pin x (k+110)=xor d (sign (prior p j)) ∧
    cell x (k+193) 517=v ∧ cell x (k+220) 518=v ∧
    Penta.Tern.pin x (phase p (j+1)+15)=(state p a b j).2 ∧
    Penta.Tern.pin x (phase p (j+2)+15)=v ∧ Penta.Tern.lamp x (phase p (j+2)+17)=v := by
  let p := controlled s w
  have e := configured s w j
  dsimp only at e
  have d := encoded p a b tail j e
  have pointEq : point p j=siteOf w j := by
    have t : phase p j+110=clock w j := programDates s w .front j
    rw [point,siteOf,← t]
    omega
  have cancel : ∀x y : Bool,xor (xor x y) y=x := by decide
  rw [pointEq,cancel] at d
  have t := feedback p a b tail j
  dsimp only at t
  have en : (p j).1=.controlled (xor (s j) (sign (prior p j))) (sign (prior p j)) := e
  rw [en,effect,cancel] at t
  dsimp only
  rw [d,pinCell,← grid]
  have l := (lamp p a b tail (j+2)).trans (pin p a b tail (j+2)).symm
  exact ⟨rfl,(active p a b tail j).input e,t.1,t.2.1,t.2.2.1,t.2.2.2,l.trans t.2.2.2⟩

/-- Change just the receiving pin to the encoded value of v.
Both old records still participate in the same controlled write. -/
theorem controlTest (a b : Bool) (tail : Row) (j : Nat) (v : Bool) :
    let p := controlled s w
    let f := sign (prior p j)
    let z := xor (state p a b j).1 ((state p a b j).2 && v)
    let k := phase p j+110
    let y := changed (row p a b tail) k (xor v f)
    run y 3237 (-12-18*((phase p j:Int)+193)+517)=z ∧
    laterPin y k (phase p (j+1)+15)=(state p a b j).2 ∧
    laterPin y k (phase p (j+2)+15)=z := by
  let p := controlled s w
  have h := configured s w j
  dsimp only at h
  have e := replacePin p a b tail j h (xor v (sign (prior p j)))
  dsimp only at e
  rw [show ∀f a b v,output .front f a b (xor v f)=xor a (b && v) by decide] at e
  exact e

end Rule30.DrumEast.Lamp.Stream
