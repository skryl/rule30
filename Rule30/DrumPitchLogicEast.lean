import Rule30.DrumPitchLogicEastAlign

/-! Both operands come from the east, after a physical Lamp transfer.
At the first programmed receipt the pair and its NAND are already present.
The controller for later slots uses no knowledge of the operand pair. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East
open DrumMirror.Rail (Held Tape code shifted)
open Routing.Op (LeftEq)
open Packet (Has)
open Rule30.DrumEast
open Recurrent (frame frame_add translate toggle)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

open Two.Feedback.Control

/-- The caller supplies an ordinary command sequence and any finite
prefix needed before it. Both are independent of the two eastern bits. -/
def west (s : Supply.Script) (c : List Nat) : Row := fun i =>
  code (c ++ Supply.tape s 0 (-i).toNat) i

def origin (s : Supply.Script) (c : List Nat) (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then source (west s c) i else if i<710 then (Lamp.start a b).testBit i.toNat else tail (i-12)

theorem apart (s : Supply.Script) (c : List Nat) (a b u v : Bool) (tail : Row)
    (i : Int) (h : i≠209) (k : i≠219) :
    DrumMirror.Rail.shift (origin s c a b tail) (-12) i=DrumMirror.Rail.shift (origin s c u v tail) (-12) i := by
  simp only [DrumMirror.Rail.shift,origin]
  split
  · rfl
  split
  · exact (Lamp.isolated a b _ (by omega) (by omega)).trans
      (Lamp.isolated u v _ (by omega) (by omega)).symm
  rfl

theorem prepared (s : Supply.Script) (h : ∀j,0<(s j).length) (c : List Nat) (m : Nat) :
    Tape (west s c) (c++Supply.tape s 0 m) := by
  intro i lo hi
  let k := (-i).toNat
  have t := DrumMirror.Rail.Infinite.fixed (c++Supply.tape s 0 m)
    (Supply.tape s (0+m) k) i lo hi
  have z := DrumMirror.Rail.Infinite.fixed (c++Supply.tape s 0 k)
    (Supply.tape s (0+k) m) i
    (by rw [List.length_append]; have := Supply.enough _ h 0 k; unfold k at *; omega) hi
  rw [List.append_assoc,← Supply.splitTape] at t z
  rw [Nat.add_comm k m] at z
  exact z.symm.trans t

theorem beginning (s : Supply.Script) (c : List Nat) (a b : Bool) (tail : Row) :
    LeftEq (origin s c a b tail) (source (west s c)) ∧
    Has (origin s c a b tail) 0 710 (Lamp.start a b) := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i l
  rw [origin,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem finite {x y : Row} {qs : List Nat} (e : LeftEq x (Dense.load qs y))
    (ok : qs.all Dense.safe=true) : Tape x qs := by
  induction qs generalizing x with
  | nil =>
    intro i lo hi
    rw [List.length_nil] at lo
    omega
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [Dense.load] at e
    obtain ⟨p,t⟩ := Routing.Op.readied (Dense.shielded ok.1) e
    have a := ih t ok.2
    have b := (Dense.cmd q).fills (code qs) (19*qs.length)
    rw [Tape,List.length_cons,show 19*(qs.length+1)=19+19*qs.length by omega,code]
    exact Routing.Op.recover (Dense.shielded ok.1) p b.1
      (n:=19*qs.length) (fun i lo hi => (a i lo hi).trans (b.2 i lo hi).symm)

theorem pin (s : Supply.Script) (c : List Nat) (a b : Bool) (tail : Row) :
    Penta.Tern.pin (DrumMirror.Rail.shift (origin s c a b tail) (-12)) 90=a := by
  obtain ⟨h,d⟩ := beginning s c a b tail
  rw [source] at h
  have e := DrumEast.progress h d (Roll.safePlain 225) (Lamp.loaded a b)
  rw [show (Roll.plain 225).length=225 by rfl] at e
  have t := finite e.1 Lamp.safeApproach
  have z := Lamp.first (a:=a) (b:=b) (ys:=[]) ⟨by rw [List.append_nil];exact t,e.2⟩
  have v := (z 11 (by decide)).symm
  rw [←frame_add,frame,(by decide : ∀q : Bool,(975945+2048*q.toNat).testBit 11=q) a] at v
  rw [Penta.Tern.pin,Penta.Tern.frame,shifted]
  exact v

theorem dispatch (s : Supply.Script) (h : ∀j,0<(s j).length) (n : Nat) (c : List Nat)
    (a b : Bool) (tail : Row) (f : Bool) :
    let x := origin s (control n++c) a b tail
    let y := arrive x f
    run (frame (frame x 225) 51) 8 11=a ∧ Trace y 3 7 0 ∧ Trace (stepBy y 7) 0 (5*n) 0 ∧
      ∀m,Held (stepBy y (7+5*n)) (c++Supply.tape s 0 m) 20 (entry (mk (xor a f) b)) := by
  obtain ⟨t,d⟩ := beginning s (control n++c) a b tail
  obtain ⟨lit,e,g⟩ := transport t d f
  have z (m : Nat) : Held (exit (origin s (control n++c) a b tail) f)
      (control n++(c++Supply.tape s 0 m)) 34 (turned (mk (xor a f) b)) := by
    rw [←List.append_assoc]
    exact ⟨fun i lo hi => (e _ hi).trans (prepared s h _ m i lo hi),g⟩
  exact ⟨lit,(resume (z 0)).2.1,(resume (z 0)).2.2,fun m => (resume (z m)).1⟩

def base (p : Program) (n R : Nat) := origin (Logic.script p R) (control n++[])

def row (p : Program) (n R : Nat) (a b : Bool) (tail : Row) := DrumMirror.Rail.shift (base p n R a b tail) (-12)

variable (p : Program) (n : Nat) {R : Nat} (a b : Bool) (tail : Row)

theorem inputs (R : Nat) : row p n R a b tail 209=a ∧ row p n R a b tail 219=b :=
  Lamp.selected a b

theorem only (R : Nat) (u v : Bool) (i : Int) (h : i≠209) (k : i≠219) :
    row p n R a b tail i=row p n R u v tail i :=
  apart _ _ _ _ _ _ _ _ h k

theorem exterior (R : Nat) (i : Int) (h : 698≤i) : row p n R a b tail i=tail i := by
  rw [row,DrumMirror.Rail.shift,base,origin,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem programmed (h : 2≤R) (f : Bool) :
    let x := base p n R a b tail
    let y := arrive x f
    run (frame (frame x 225) 51) 8 11=a ∧ Trace y 3 7 0 ∧ Trace (stepBy y 7) 0 (5*n) 0 ∧
      Stored p R 0 (stepBy y (7+5*n)) (mk (xor a f) b) :=
  dispatch _ (positive p h) n [] a b tail f

/-- At global block 188 the phase change is complete. The second branch
is the ordinary orbit. Both branches have identical observation sites. -/
def receive (x : Row) (f : Bool) :=
  if f then DrumMirror.Rail.shift (run (Penta.Tern.invert x 92) 3736) 3384 else Penta.Tern.frame x 188

theorem sameSite {x : Row} {u v : Nat} {i j : Int} (e : u=v) (s : i=j) :
    run x u i=run x v j := by rw [e,s]

theorem prior (x : Row) (i : Int) :
    run (frame (frame x 225) 51) 8 i=run (DrumMirror.Rail.shift x (-12)) 3596 (i-1668) := by
  rw [←frame_add]
  unfold frame
  rw [translate,←run_add,shifted]
  exact sameSite (by decide) (by omega)

theorem arriveAt (x : Row) (f : Bool) :
    arrive x f=DrumMirror.Rail.shift (run (endRow (frame x 225) f) 35) 19 := by
  have e : exit x f=DrumMirror.Rail.shift (run (endRow (frame x 225) f) 9) 7 := by
    funext i
    rw [exit,Routing.Op.turn,DrumMirror.Rail.shift]
    change run _ 9 (i+9-16)=run _ 9 (i-7)
    exact sameSite rfl (by omega)
  funext i
  rw [arrive,frame,e,shifted,←run_add,DrumMirror.Rail.shift]
  exact sameSite (by decide) (by omega)

theorem physical (x : Row) (f : Bool) :
    film (arrive x f)=receive (DrumMirror.Rail.shift x (-12)) f := by
  cases f with
  | false =>
    funext i
    rw [arriveAt,film,DrumMirror.Rail.shift,shifted,←run_add,ordinary,←frame_add]
    unfold frame
    rw [translate,←run_add,receive,if_neg (by decide),Penta.Tern.frame,shifted]
    exact sameSite (by decide) (by omega)
  | true =>
    have e : Lamp.trial (frame (frame x 225) 51) true=
        DrumMirror.Rail.shift (Penta.Tern.invert (DrumMirror.Rail.shift x (-12)) 92) 1668 := by
      funext i
      rw [Lamp.trial,if_pos rfl,toggle,DrumMirror.Rail.shift,Penta.Tern.invert,toggle,prior x i]
      split <;> split <;> first | omega | rfl
    funext i
    rw [arriveAt,film,DrumMirror.Rail.shift,shifted,←run_add,endRow]
    unfold frame
    rw [translate,←run_add]
    unfold Lamp.exit
    unfold frame at e
    rw [translate,←run_add,e,shifted,receive,if_pos rfl,DrumMirror.Rail.shift]
    exact sameSite (by decide) (by omega)

theorem silent (h : 2≤R) (f : Bool) (i : Nat) (l : i<7+5*n) :
    let y := receive (row p n R a b tail) f
    Penta.Tern.pin y i=false ∧ (watched (188+i)=true → Penta.Tern.lamp y i=false) := by
  have t := programmed p n a b tail h f
  by_cases e : i<7
  · have z := t.2.1 i e
    rw [physical] at z
    refine ⟨z.1,fun w => z.2 ?_⟩
    simp only [watched,decide_eq_true_eq] at w ⊢
    omega
  have z := t.2.2.1 (i-7) (by omega)
  rw [place,physical,Penta.Tern.pin,←compose,←atLamp,←compose,show 7+(i-7)=i by omega,atLamp] at z
  refine ⟨z.1,fun w => z.2 ?_⟩
  simp only [watched,decide_eq_true_eq] at w ⊢
  omega

theorem transfer (h : 2≤R) (f : Bool) :
    let x := row p n R a b tail
    let y := Penta.Tern.frame (receive x f) (7+5*n)
    Penta.Tern.lamp x 92=a ∧ y (-1)=xor a f ∧ y 2=b ∧ y 4=(!(xor a f && b)) ∧
      Fresh p R 0 y (mk (xor a f) b) := by
  obtain ⟨v,_,_,z⟩ := programmed p n a b tail h f
  rw [prior] at v
  have t := z.enter
  rw [place,physical] at t
  have bits := Door.pins (t.1 0)
  have d : ∀u v,front (mk u v)=u ∧ rear (mk u v)=v := by decide
  rw [status,(d _ _).1,(d _ _).2] at t
  exact ⟨v,bits.1.trans (d _ _).1,bits.2.trans (d _ _).2,t.2,t.1⟩

theorem epoch (h : 2≤R) (f : Bool) (j : Nat) :
    Fresh p R j (Penta.Tern.frame (receive (row p n R a b tail) f) (7+5*n+20*R*j))
      (state p (mk (xor a f) b) j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact (transfer p n a b tail h f).2.2.2.2
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,compose,state];exact (ih.next h).1

/-- The same operation stream runs for both lamp values. -/
theorem observe (h : 2≤R) (f : Bool) (j : Nat) :
    let y := Penta.Tern.frame (receive (row p n R a b tail) f) (7+5*n+20*R*j)
    let v := state p (mk (xor a f) b) j
    y (-1)=front v ∧ y 2=rear v ∧ Signals y R v ∧
    Penta.Tern.frame y (20*R) 4=status (p j v) := by
  have e := epoch p n a b tail h f j
  have t := Door.pins (e 0)
  exact ⟨t.1,t.2,(runSlot h (e 0)).2,(e.next h).2⟩

/-- Literal receipt on the original Pitch grid. -/
theorem receipt (h : 2≤R) :
    let x := row p n R a b tail
    let y := Penta.Tern.frame x (195+5*n)
    Penta.Tern.lamp x 92=a ∧ y (-1)=a ∧ y 2=b ∧ y 4=(!(a && b)) ∧ Fresh p R 0 y (mk a b) := by
  have t := transfer p n a b tail h false
  dsimp only at t
  rw [receive,if_neg (by decide),←compose,show 188+(7+5*n)=195+5*n by omega,Bool.xor_false] at t
  exact t

theorem causal (h : 2≤R) :
    let x := row p n R a b tail
    let k := 195+5*n
    let y := run (Penta.Tern.invert x 92) (39*k-3596)
    y (-1-18*(k:Int))=(!a) ∧ y (2-18*(k:Int))=b ∧ y (4-18*(k:Int))=(!(!a && b)) := by
  have t := transfer p n a b tail h true
  dsimp only at t ⊢
  simp only [receive,if_true,Penta.Tern.frame,shifted,←run_add,Bool.xor_true] at t
  refine ⟨Eq.trans ?_ t.2.1,Eq.trans ?_ t.2.2.1,Eq.trans ?_ t.2.2.2.1⟩ <;>
    exact sameSite (by omega) (by omega)

theorem global (h : 2≤R) (j : Nat) :
    let y := Penta.Tern.frame (row p n R a b tail) (195+5*n+20*R*j)
    let v := state p (mk a b) j
    y (-1)=front v ∧ y 2=rear v ∧ Signals y R v ∧ Penta.Tern.frame y (20*R) 4=status (p j v) := by
  have e := observe p n a b tail h false j
  dsimp only at e
  rw [receive,if_neg (by decide),←compose,
    show 188+(7+5*n+20*R*j)=195+5*n+20*R*j by omega,Bool.xor_false] at e
  exact e

def station (x : Row) (k : Nat) :=
  DrumMirror.Rail.shift (run x (7315+39*k)) (3391+18*(k:Int))

theorem stationAt (x : Row) (k : Nat) :
    stepBy (arrive x false) k=station (DrumMirror.Rail.shift x (-12)) k := by
  funext i
  rw [stepBy,frame,arriveAt,shifted,←run_add,ordinary,←frame_add]
  unfold frame
  rw [translate,←run_add,station,DrumMirror.Rail.shift,shifted]
  exact sameSite (by omega) (by omega)

theorem stored (h : 2≤R) (j : Nat) :
    Stored p R j (station (row p n R a b tail) (7+5*n+20*R*j)) (state p (mk a b) j) := by
  rw [row,←stationAt]
  induction j with
  | zero =>
    have z := (programmed p n a b tail h false).2.2.2
    rw [Bool.xor_false] at z
    rw [Nat.mul_zero,Nat.add_zero]
    exact z
  | succ j ih =>
    have t := ih.enter.1.store h
    rw [toRelease,←stepBy_add,show 1+(20*R-1)=20*R by omega,←stepBy_add] at t
    rw [state,Nat.mul_succ,←Nat.add_assoc]
    exact t

/-- An eventually periodic controller has an ultimately periodic west
even after the finite transfer and the nine-tick phase change. -/
theorem repeating (q : Supply.Script) (x : Row) (start r s d : Nat)
    (hr : 0<r) (hd : 0<d) (cycle : ∀j,s≤j → q (j+d)=q j)
    (left : ∀j,s≤j → ∀i,i<0 → station x (start+r*j) i=Supply.west q j i) :
    eventuallyRepeats x := by
  have same (j m : Nat) (l : s≤j) : Supply.tape q (j+d) m=Supply.tape q j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+d+1=j+1+d by omega,ih _ (by omega),cycle j l]
  have pos : 0<r*d := Nat.mul_pos hr hd
  have eq := Nat.mul_add r s d
  apply half_period (7315+39*(start+r*(s+d))) (7315+39*(start+r*s)) (57*(r*d))
    (-10706-57*↑(start+r*(s+d):Nat)) (by omega)
  intro i l
  let k := i+10706+57*↑(start+r*(s+d):Nat)
  have neg : k<0 := by unfold k;omega
  have z := left (s+d) (by omega) k neg
  have v := left s (Nat.le_refl _) k neg
  rw [station,DrumMirror.Rail.shift,Supply.west,same s _ (Nat.le_refl _)] at z
  rw [station,DrumMirror.Rail.shift,Supply.west] at v
  rw [Ruler.frame,Ruler.frame]
  refine Eq.trans ?_ ((z.trans v.symm).trans ?_)
  · exact sameSite rfl (by unfold k;omega)
  exact sameSite rfl (by unfold k;omega)

theorem periodic (h : 2≤R) (s d : Nat) (hd : 0<d)
    (cycle : ∀j,s≤j → p (j+d)=p j) : eventuallyRepeats (row p n R a b tail) := by
  apply repeating (Logic.script p R) _ (7+5*n) (20*R) s d (by omega) hd
  · intro j l; rw [Logic.script,Logic.script,cycle j l]
  exact fun j _ => (stored p n a b tail h j).left h

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East
