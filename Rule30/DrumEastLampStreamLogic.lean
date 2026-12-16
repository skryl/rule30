import Rule30.DrumEastLampStreamLogicTable

/-! Three Lamp gates realize every transformation of the two records.
A fourth slot supplies a fresh bit. Its controlled XOR writes any
Boolean function of the three inputs into the continuing register. -/
namespace Rule30.DrumEast.Lamp.Stream.Logic
open Recurrent (frame frame_add)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

abbrev Table := Fin 256

def op (f : Table) (k : Nat) : Gate.Op :=
  ⟨(plans >>> (12*f.val+4*k))%16,by omega⟩

def eval (f : Table) (a b c : Bool) := f.val.testBit (4*a.toNat+2*b.toNat+c.toNat)
def delta (f : Table) (a b : Bool) := xor (eval f a b false) (eval f a b true)
def pair (f : Table) (a b : Bool) := (eval f a b false,delta f a b)

def execute (f : Table) (a b : Bool) :=
  let d := Gate.result (op f 0) a b
  let u := Gate.result (op f 1) b d
  (u,Gate.result (op f 2) d u)

theorem certified : ∀f a b,execute f a b=pair f a b := by decide +kernel

theorem combine (f : Table) (a b c : Bool) :
    xor (eval f a b false) (delta f a b && c)=eval f a b c := by
  unfold delta
  cases c <;> cases eval f a b false <;> cases eval f a b true <;> rfl

private def encode (a b c d e f g h : Bool) : Table :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+
    64*g.toNat+128*h.toNat)%256,by omega⟩

private theorem encoded : ∀a b c d e f g h,
    let t := encode a b c d e f g h
    eval t false false false=a ∧ eval t false false true=b ∧
    eval t false true false=c ∧ eval t false true true=d ∧
    eval t true false false=e ∧ eval t true false true=f ∧
    eval t true true false=g ∧ eval t true true true=h := by decide +kernel

def table (f : Bool → Bool → Bool → Bool) :=
  encode (f false false false) (f false false true)
    (f false true false) (f false true true) (f true false false) (f true false true)
    (f true true false) (f true true true)

theorem allFunctions (f : Bool → Bool → Bool → Bool) (a b c : Bool) :
    eval (table f) a b c=f a b c := by
  unfold table
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := encoded (f false false false) (f false false true)
    (f false true false) (f false true true) (f true false false) (f true false true)
    (f true true false) (f true true true)
  cases a <;> cases b <;> cases c <;> assumption

abbrev Map := Bool → Bool → Bool × Bool

def pairTable (g : Map) := table (fun a b c => xor (g a b).1 ((g a b).2 && c))

theorem allPairs (g : Map) (a b : Bool) : execute (pairTable g) a b=g a b := by
  rw [certified,pair,delta,pairTable,allFunctions,allFunctions]
  exact (show ∀p : Bool × Bool,(xor p.1 (p.2 && false),
    xor (xor p.1 (p.2 && false)) (xor p.1 (p.2 && true)))=p by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> rfl) (g a b)

/-- Three is sharp for arbitrary maps using ordinary binary shifts.
For the target (false,a), a two-step attempt must forget a after
step one, even when the other input is fixed at zero. -/
theorem sharp :
    (¬∀a b : Bool,(a,b)=(false,a)) ∧
    (∀g : Gate.Op,¬∀a b,(b,Gate.result g a b)=(false,a)) ∧
    (∀g h : Gate.Op,¬∀a b,(Gate.result g a b,Gate.result h b (Gate.result g a b))=(false,a)) := by
  refine ⟨fun e => Bool.noConfusion (congrArg Prod.fst (e true false)),?_,?_⟩
  · intro g e
    exact Bool.noConfusion (congrArg Prod.fst (e true true))
  intro g h e
  obtain ⟨u,v⟩ := Prod.mk.inj (e false false)
  obtain ⟨r,t⟩ := Prod.mk.inj (e true false)
  rw [u] at v
  rw [r] at t
  exact Bool.noConfusion (v.symm.trans t)

structure Group (p : Program) (j : Nat) (f : Table) (c : Bool) : Prop where
  gate0 : (p j).1=.gate (op f 0)
  gate1 : (p (j+1)).1=.gate (op f 1)
  gate2 : (p (j+2)).1=.gate (op f 2)
  input : (p (j+3)).1=.controlled c false

def schedule (tables : Nat → Table) (bits : Nat → Bool) (waits : Nat → Nat) : Program :=
  fun i => (if i%4=3 then .controlled (bits (i/4)) false else .gate (op (tables (i/4)) (i%4)),waits i)

theorem group (tables : Nat → Table) (bits : Nat → Bool) (waits : Nat → Nat) (i : Nat) :
    Group (schedule tables bits waits) (4*i) (tables i) (bits i) := by
  constructor <;> dsimp only [schedule]
  · rw [show 4*i%4=0 by omega,show 4*i/4=i by omega];rfl
  · rw [show (4*i+1)%4=1 by omega,show (4*i+1)/4=i by omega];rfl
  · rw [show (4*i+2)%4=2 by omega,show (4*i+2)/4=i by omega];rfl
  rw [show (4*i+3)%4=3 by omega,show (4*i+3)/4=i by omega];rfl

variable {p : Program} {j : Nat} {f : Table} {c : Bool}

theorem triple (a b : Bool)
    (g0 : (p j).1=.gate (op f 0)) (g1 : (p (j+1)).1=.gate (op f 1))
    (g2 : (p (j+2)).1=.gate (op f 2)) :
    state p a b (j+3)=execute f (state p a b j).1 (state p a b j).2 := by
  rw [state,g2,effect,state,g1,effect,state,g0,effect]
  rfl

def machine (maps : Nat → Map) (waits : Nat → Nat) : Program :=
  fun i => (.gate (op (pairTable (maps (i/3))) (i%3)),waits i)

theorem transformation (maps : Nat → Map) (waits : Nat → Nat) (a b : Bool) (i : Nat) :
    let p := machine maps waits
    let q := state p a b (3*i)
    state p a b (3*(i+1))=maps i q.1 q.2 := by
  dsimp only
  rw [Nat.mul_succ]
  refine (triple (f:=pairTable (maps i)) (p:=machine maps waits) (j:=3*i) a b ?_ ?_ ?_).trans
    (allPairs (maps i) _ _)
  · dsimp only [machine]
    rw [show 3*i/3=i by omega,show 3*i%3=0 by omega]
  · dsimp only [machine]
    rw [show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega]
  dsimp only [machine]
  rw [show (3*i+2)/3=i by omega,show (3*i+2)%3=2 by omega]

theorem Group.compiled (g : Group p j f c) (a b : Bool) :
    let q := state p a b j
    state p a b (j+3)=pair f q.1 q.2 :=
  (triple a b g.gate0 g.gate1 g.gate2).trans (certified f _ _)

theorem Group.advanced (g : Group p j f c) (a b : Bool) :
    let q := state p a b j
    state p a b (j+4)=(delta f q.1 q.2,eval f q.1 q.2 c) := by
  rw [state,g.input,effect,g.compiled,pair]
  dsimp only
  rw [Bool.xor_false,combine]

theorem Group.physical (g : Group p j f c) (a b : Bool) (tail : Row) :
    let x := row p a b tail
    let u := Penta.Tern.lamp x (phase p j+17)
    let v := Penta.Tern.pin x (phase p (j+1)+15)
    let k := phase p (j+3)
    let z := eval f u v c
    Penta.Tern.pin x (k+110)=c ∧ cell x (k+193) 517=z ∧ cell x (k+220) 518=z ∧
      Penta.Tern.pin x (phase p (j+4)+15)=delta f u v ∧
      Penta.Tern.pin x (phase p (j+5)+15)=z ∧ Penta.Tern.lamp x (phase p (j+5)+17)=z := by
  have h := (active p a b tail (j+3)).input (m:=.front) (c:=c) (f:=false) g.input
  have e := feedback p a b tail (j+3)
  dsimp only at e
  rw [lamp,g.compiled,g.input,effect,pair] at e
  dsimp only at e
  rw [Bool.xor_false,combine] at e
  have l := (lamp p a b tail (j+5)).trans (pin p a b tail (j+5)).symm
  dsimp only
  rw [lamp,pin p a b tail (j+1),pinCell,← grid]
  exact ⟨h,e.1,e.2.1,e.2.2.1,e.2.2.2,l.trans e.2.2.2⟩

/-! Diagnostic path. A single flip of the first lamp can be followed
by an independent replacement of the fourth slot's receiving pin.
All waits and the rest of the program stay fixed. -/
def startLast (p : Program) (j : Nat) (x : Row) (flip : Bool) :=
  let r := frame (Lamp.next x flip) (300*(p j).2)
  let s := frame r (660+300*(p (j+1)).2)
  frame s (660+300*(p (j+2)).2)

theorem Group.afterFlip {x : Row} {a b : Bool} (g : Group p j f c) (h : Live p j x a b)
    (flip : Bool) :
    Live p (j+3) (startLast p j x flip) (eval f (xor a flip) b false) (delta f (xor a flip) b) := by
  have u : Live p (j+1) (frame (Lamp.next x flip) (300*(p j).2)) b
      (Gate.result (op f 0) (xor a flip) b) := by
    intro k
    have t := h.openSlot k
    rw [g.gate0,commands] at t
    exact Gate.retain (Gate.cycle t flip).2
  have v := u.advance
  rw [g.gate1,effect] at v
  have w := v.advance
  rw [g.gate2,effect] at w
  have r : Live p (j+3) (startLast p j x flip) (execute f (xor a flip) b).1
      (execute f (xor a flip) b).2 := w
  rw [certified,pair] at r
  exact r

theorem Group.diagnostic {x : Row} {a b : Bool} (g : Group p j f c) (h : Live p j x a b)
    (flip v : Bool) :
    let y := frame (startLast p j x flip) 330
    let z := put y 11 v
    let answer := eval f (xor a flip) b v
    let saved := delta f (xor a flip) b
    let r := frame z (330+300*(p (j+3)).2)
    run (frame x 51) 8 11=a ∧ y 11=c ∧ frame z 249 517=answer ∧
    Live p (j+4) r saved answer ∧ frame r 45 11=saved ∧
    frame (frame r (660+300*(p (j+4)).2)) 45 11=answer := by
  have e := g.afterFlip h flip
  have t := e.write (m:=.front) (c:=c) (f:=false) g.input v
  dsimp only [output] at t
  rw [Bool.xor_false,combine] at t
  exact ⟨h.emit,e.input (m:=.front) (c:=c) (f:=false) g.input,t.1,t.2,t.2.pin,t.2.advance.pin⟩


set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
open DrumMirror.Rail (shift shifted)
open Recurrent (translate toggle)
open Roll (atSame)

def light (p : Program) (j : Nat) := phase p j+17
def receipt (p : Program) (j : Nat) := phase p (j+3)+110

def afterLight (p : Program) (j : Nat) (x : Row) (flip : Bool) :=
  let y := run x (39*light p j+8)
  if flip then toggle y (-1-18*(light p j:Int)) else y

def beforeInput (p : Program) (j : Nat) (x : Row) (flip : Bool) :=
  run (afterLight p j x flip) (39*receipt p j-(39*light p j+8))

private theorem lightFrame (p : Program) (j : Nat) (a b : Bool) (tail : Row) (flip : Bool) :
    trial (frame (frame (base p a b tail) (3*phase p j)) 51) flip=
      shift (afterLight p j (row p a b tail) flip) (12+18*(light p j:Int)) := by
  have e (i : Int) : run (frame (frame (base p a b tail) (3*phase p j)) 51) 8 i=
      run (row p a b tail) (39*light p j+8) (i-(12+18*(light p j:Int))) := by
    rw [← frame_add]
    unfold frame
    rw [translate,← run_add,row,shifted,light]
    exact atSame (by omega) (by omega)
  funext i
  cases flip
  · exact e i
  rw [trial,if_pos rfl,toggle,e,shift,afterLight]
  rw [if_pos rfl,toggle]
  split <;> split
  · rfl
  · omega
  · omega
  rfl

private theorem inputFrame (p : Program) (j : Nat) (a b : Bool) (tail : Row) (flip : Bool) :
    frame (startLast p j (frame (base p a b tail) (3*phase p j)) flip) 330=
      shift (beforeInput p j (row p a b tail) flip) (12+18*(receipt p j:Int)) := by
  funext i
  rw [startLast,Lamp.next,contact,← frame_add,← frame_add,← frame_add,← frame_add,← frame_add]
  unfold frame exit
  rw [translate,← run_add]
  have h := lightFrame p j a b tail flip
  unfold frame at h
  rw [h,shifted,shift,beforeInput,light,receipt,phase,phase,phase]
  exact atSame (by omega) (by omega)

/-- Flip or keep the actual first Pitch lamp. Then set the fourth
slot's physical pin to v. The measured eastern write and the two
returning pins follow the same truth table with both substitutions. -/
theorem Group.experiment (g : Group p j f c) (a b : Bool) (tail : Row) (flip v : Bool) :
    let x := row p a b tail
    let y := beforeInput p j x flip
    let k := receipt p j
    let z := put y (-1-18*(k:Int)) v
    let u := xor (Penta.Tern.lamp x (light p j)) flip
    let r := Penta.Tern.pin x (phase p (j+1)+15)
    y (-1-18*(k:Int))=c ∧ run z 3237 (-12-18*((k:Int)+83)+517)=eval f u r v ∧
      laterPin z k (phase p (j+4)+15)=delta f u r ∧
      laterPin z k (phase p (j+5)+15)=eval f u r v := by
  obtain ⟨_,m,n,_,r,t⟩ := g.diagnostic (active p a b tail j) flip v
  let y := beforeInput p j (row p a b tail) flip
  let k := receipt p j
  have w : put (shift y (12+18*(k:Int))) 11 v=
      shift (put y (-1-18*(k:Int)) v) (12+18*(k:Int)) := by
    funext i
    simp only [put,shift]
    split <;> split
    · rfl
    · omega
    · omega
    rfl
  rw [inputFrame,shift,show 11-(12+18*(receipt p j:Int))= -1-18*(receipt p j:Int) by omega] at m
  rw [inputFrame,w,frame,shifted] at n
  rw [inputFrame,w,← frame_add,frame,shifted] at r
  rw [inputFrame,w,← frame_add,← frame_add,frame,shifted] at t
  dsimp only [light,laterPin]
  rw [lamp,pin]
  refine ⟨m,Eq.trans ?_ n,Eq.trans ?_ r,Eq.trans ?_ t⟩
  · unfold k
    exact atSame (by omega) (by omega)
  · unfold k receipt
    have d : phase p (j+4)=phase p (j+3)+220+100*(p (j+3)).2 := rfl
    exact atSame (by omega) (by omega)
  unfold k receipt
  have d : phase p (j+4)=phase p (j+3)+220+100*(p (j+3)).2 := rfl
  have e : phase p (j+5)=phase p (j+4)+220+100*(p (j+4)).2 := rfl
  exact atSame (by omega) (by omega)

end Rule30.DrumEast.Lamp.Stream.Logic
