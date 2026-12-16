import Rule30.DrumPitchLogicEast
import Rule30.DrumPitchLogicNinePanel

/-! Deliver both eastern bits to any 54-block controller on its
own clock. The first card consumes the eastern lamp as its front
input, emits the data and report pairs, then rearms the entire
controller with the new phase. No pin write is used. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East.Nine
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

def first : Ops := [1,2,2]
def second : Ops := [2,13,5]
def gap := first++second
def middle (u : Data) : Label := [3,2,4,1][u.val]!

theorem checked : ∀u, verify 0 (middle u) 0 first (entryState u)=true ∧
    verify 0 (entryState u) 4 second (middle u)=true := by decide +kernel

def Dark (x : Row) (n : Nat) :=
  (∀i,i<6*n → Penta.Tern.pin x i=false) ∧
  ∀k,k<n → Penta.Tern.lamp x (6*k+2)=false ∧ Penta.Tern.lamp x (6*k+3)=false

variable {x : Row} {ys : List Nat} {u : Data}

theorem one (h : Held x (codes gap++ys) 20 (entry u)) :
    Held (stepBy x 6) ys 20 (entry u) ∧ Dark (film x) 1 := by
  rw [gap,append,List.append_assoc,←(packet u).1] at h
  obtain ⟨a,b⟩ := execute h (checked u).1
  obtain ⟨c,d⟩ := execute a (checked u).2
  rw [show first.length=3 by rfl] at c b d
  rw [show second.length=3 by rfl] at c d
  rw [←stepBy_add,(packet u).1] at c
  refine ⟨c,?_,?_⟩
  · intro i l
    by_cases v : i<3
    · exact (b i v).1
    have z := (d (i-3) (by omega)).1
    rw [place,Penta.Tern.pin,←compose,show 3+(i-3)=i by omega] at z
    exact z
  intro k l
  rw [show k=0 by omega]
  have z := (d 0 (by decide)).2 rfl
  rw [place,←atLamp,←compose,atLamp] at z
  exact ⟨(b 2 (by decide)).2 rfl,z⟩

theorem delay (n : Nat) (h : Held x (codes (loop gap n)++ys) 20 (entry u)) :
    Held (stepBy x (6*n)) ys 20 (entry u) ∧ Dark (film x) n := by
  induction n generalizing x with
  | zero =>
    rw [Nat.mul_zero,stepBy_zero]
    exact ⟨h,fun i l => False.elim (by omega),fun k l => False.elim (by omega)⟩
  | succ n ih =>
    rw [loop,append,List.append_assoc] at h
    obtain ⟨v,e⟩ := one h
    obtain ⟨w,g⟩ := ih v
    rw [place] at g
    rw [Nat.mul_succ,Nat.add_comm (6*n),stepBy_add]
    refine ⟨w,?_,?_⟩
    · intro i l
      by_cases r : i<6
      · exact e.1 i r
      have z := g.1 (i-6) (by omega)
      rw [Penta.Tern.pin,←compose,show 6+(i-6)=i by omega] at z
      exact z
    intro k l
    cases k with
    | zero => exact e.2 0 (by decide)
    | succ k =>
      have z := g.2 k (by omega)
      rw [←atLamp,←compose,←atLamp,←compose,show 6+(6*k+2)=6*(k+1)+2 by omega,
        show 6+(6*k+3)=6*(k+1)+3 by omega,atLamp,atLamp] at z
      exact z

/-- The first six-block group starts on block 210. The first card
starts on block 216. Each additional wait covers a full card. -/
def groups (s : Nat) := 1+9*s
def index (s : Nat) := 54*(4+s)
def prelude (s : Nat) := codes (loop gap (groups s))

variable (p : Radix.Plan) (s : Nat) (a b : Bool) (tail : Row)

def base := origin (Radix.script p) (control 3++prelude s) a b tail
def row := DrumMirror.Rail.shift (base p s a b tail) (-12)
def point (x : Row) (s : Nat) (f : Bool) := Penta.Tern.frame (receive x f) (22+6*groups s)

theorem inputs :
    row p s a b tail 209=a ∧ row p s a b tail 219=b ∧
    Penta.Tern.pin (row p s a b tail) 90=a ∧ Penta.Tern.lamp (row p s a b tail) 92=a := by
  have t := (dispatch _ (Radix.positive p) 3 (prelude s) a b tail false).1
  rw [prior] at t
  have d := DrumEast.Lamp.selected a b
  exact ⟨d.1,d.2,pin _ _ _ _ _,t⟩

theorem only (v w : Bool) (i : Int) (h : i≠209) (k : i≠219) :
    row p s a b tail i=row p s v w tail i :=
  apart _ _ _ _ _ _ _ _ h k

theorem delivered (f : Bool) (m : Nat) :
    let y := arrive (base p s a b tail) f
    Held (stepBy y (22+6*groups s)) (Supply.tape (Radix.script p) 0 m) 20
      (entry (mk (xor a f) b)) ∧ Dark (film (stepBy y 22)) (groups s) := by
  have d := (dispatch _ (Radix.positive p) 3 (prelude s) a b tail f).2.2.2 m
  have z := delay (groups s) d
  dsimp only
  rw [stepBy_add]
  exact z

theorem quiet : Dark (Penta.Tern.frame (row p s a b tail) 210) (groups s) := by
  have z := (delivered p s a b tail false 0).2
  rw [place,physical,receive,if_neg (by decide),←compose] at z
  exact z

theorem clock (x : Row) : point x s false=Penta.Tern.frame x (index s) := by
  rw [point,receive,if_neg (by decide),←compose]
  rw [show 188+(22+6*groups s)=index s by unfold groups index;omega]

theorem ready (f : Bool) (m : Nat) :
    Radix.Ready (point (row p s a b tail) s f) (Supply.tape (Radix.script p) 1 m)
      (p 0) (mk (xor a f) b) := by
  have t := Radix.enter (c:=p 0) (ys:=Supply.tape (Radix.script p) 1 m)
    (delivered p s a b tail f (m+1)).1
  rw [place,physical] at t
  exact t

theorem observe (f : Bool) :
    let y := point (row p s a b tail) s f
    let u := mk (xor a f) b
    y (-1)=xor a f ∧ y 2=b ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
      ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output (p 0) u k ∧
        Penta.Tern.lamp y (6*k+3)=Radix.flag (p 0) u k := by
  have e := ready p s a b tail f 0
  have t := Door.pins e
  rw [(by decide : ∀a b, front (mk a b)=a),(by decide : ∀a b, rear (mk a b)=b)] at t
  exact ⟨t.1,t.2,(Radix.runSlot e).2⟩

theorem arm (f : Bool) :
    Radix.Armed p 1 (Penta.Tern.frame (point (row p s a b tail) s f) 54)
      (xor b (xor a f && (p 0).toggle)) := by
  have r : Radix.Stored p 1 (stepBy (release (point (row p s a b tail) s f)) 53)
      (xor b (xor a f && (p 0).toggle)) := by
    intro m
    have e := (Radix.runSlot (ready p s a b tail f m)).1
    rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a)] at e
    exact e
  have v := r.arm
  rw [aligned] at v
  exact v

theorem waiting (j : Nat) (l : 0<j) :
    Radix.Armed p j (Penta.Tern.frame (row p s a b tail) (index s+54*j))
      (xor b (a && (p 0).toggle)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      have t := arm p s a b tail false
      rw [clock,←compose,Bool.xor_false] at t
      exact t
    have t := ih (by omega)
    have d := t.next false
    rw [t.idle,←compose] at d
    rw [Nat.mul_succ,←Nat.add_assoc]
    simpa only [Bool.false_and,Bool.xor_false] using d

theorem actual :
    let x := row p s a b tail
    let i := index s
    Penta.Tern.pin x i=a ∧ Penta.Tern.frame x i 2=b ∧
      (∀k,k<9 → Penta.Tern.lamp x (i+(6*k+2))=Radix.output (p 0) (mk a b) k ∧
        Penta.Tern.lamp x (i+(6*k+3))=Radix.flag (p 0) (mk a b) k) ∧
      Radix.Armed p 1 (Penta.Tern.frame x (i+54)) (xor b (a && (p 0).toggle)) := by
  have h := observe p s a b tail false
  dsimp only at h ⊢
  rw [clock,Bool.xor_false] at h
  refine ⟨h.1,h.2.1,?_,waiting p s a b tail 1 (by decide)⟩
  intro k l
  have t := h.2.2.2 k l
  rw [←atLamp,←compose,←atLamp,←compose,atLamp,atLamp] at t
  exact t

/-- No further eastern inputs were scheduled. All subsequent cards
remain ready and the two samples in each group stay low. -/
theorem dormant (j k : Nat) (l : 0<j) (r : k<9) :
    let x := row p s a b tail
    let i := index s+54*j
    Penta.Tern.lamp x (i+(6*k+2))=false ∧ Penta.Tern.lamp x (i+(6*k+3))=false := by
  have z := (Radix.runSlot (waiting p s a b tail j l 0)).2.2 k r
  rw [←atLamp,←compose,←atLamp,←compose,atLamp,atLamp] at z
  have low : ∀q,front (mk false q)=false := by decide
  simpa only [Radix.output,Radix.send,Radix.flag,low,Bool.false_and,Bool.and_false] using z

/-- On a stop card the original eastern lamp is causally upstream
of the first report. The intervention changes only that one lamp. -/
theorem alarm (h : (p 0).mode=5) :
    let x := row p s true false tail
    let i := index s+3
    Penta.Tern.lamp x 92=true ∧ Penta.Tern.lamp x i=true ∧
      run (Penta.Tern.invert x 92) (39*i+8-3596) (-1-18*(i:Int))=false := by
  have t := ((actual p s true false tail).2.2.1 0 (by decide)).2
  rw [Radix.flag,h] at t
  have z := ((observe p s true false tail true).2.2.2 0 (by decide)).2
  rw [Radix.flag,h,point,receive,if_pos rfl,Penta.Tern.lamp] at z
  unfold Penta.Tern.frame at z
  rw [Recurrent.translate,←run_add,DrumMirror.Rail.shifted,←run_add] at z
  dsimp only
  refine ⟨(inputs p s true false tail).2.2.2,t,Eq.trans ?_ z⟩
  exact sameSite (by unfold groups index;omega) (by unfold groups index;omega)

theorem periodic (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (row p s a b tail) := by
  apply repeating (Radix.script p) _ (22+6*groups s) 54 2 d (by decide) hd
  · intro j _;rw [Radix.script,Radix.script,cycle]
  intro j l i hi
  cases j with
  | zero => omega
  | succ j =>
    have t := waiting p s a b tail j (by omega)
    have z := t.store false (-i).toNat
    rw [t.idle] at z
    have e : station (row p s a b tail) (22+6*groups s+54*(j+1)) =
        Socket.station (row p s a b tail) (index s+54*j+54) := by
      funext i
      rw [station,Socket.station,DrumMirror.Rail.shift,DrumMirror.Rail.shift]
      exact sameSite (by unfold groups index;omega) (by unfold groups index;omega)
    rw [e,Supply.advance _ _ _ (by decide)]
    exact z.tape i (by have v := Supply.enough _ (Radix.positive p) (j+1) (-i).toNat;omega) hi

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East.Nine
