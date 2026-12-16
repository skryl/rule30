import Rule30.DrumEastLampStreamEntry

/-! Input slots and Boolean instructions share one storage interface.
Each instruction can be followed by any number of extra waits. -/
namespace Rule30.DrumEast.Lamp.Stream
open DrumMirror.Rail (Held code shift shifted)
open Recurrent (frame frame_add)
open Roll (plain safePlain atSame)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

inductive Action where
  | supply (c flip : Bool)
  | controlled (c flip : Bool)
  | parity (c flip : Bool)
  | gate (g : Gate.Op)

def effect : Action → Bool → Bool → Bool
  | .supply c f, _, _ => xor c f
  | .controlled c f, a, b => xor a (b && xor c f)
  | .parity c f, a, b => xor (xor c f) (a && b)
  | .gate g, a, b => Gate.result g a b

def commands : Action → List Nat
  | .supply c f => offer c f
  | .controlled c f => control c f
  | .parity c f => parity c f
  | .gate g => Gate.script g

theorem count (u : Action) : (commands u).length=660 := by
  cases u with
  | supply c f => exact length c f
  | controlled c f => exact controlLength c f
  | parity c f => exact parityLength c f
  | gate g => exact Gate.length g

def feed (m : Mode) (c f : Bool) : Action := match m with
  | .copy => .supply c f
  | .front => .controlled c f
  | .rear => .parity c f

theorem feedCode (m : Mode) (c f : Bool) : commands (feed m c f)=left c++after m f := by
  cases m <;> rfl

abbrev Program := Nat → Action × Nat

def slot (u : Action × Nat) := commands u.1++Gate.waitFor u.2

def tape (p : Program) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => slot (p j)++tape p (j+1) n

def west (p : Program) : Row := fun i => code (plain 225++tape p 0 (-i).toNat) i
def base (p : Program) (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west p i else if i<710 then (start a b).testBit i.toNat else tail (i-12)
def row (p : Program) (a b : Bool) (tail : Row) := shift (base p a b tail) (-12)

def phase (p : Program) : Nat → Nat
  | 0 => 75
  | j+1 => phase p j+220+100*(p j).2

def state (p : Program) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | j+1 =>
    let s := state p a b j
    (s.2,effect (p j).1 s.1 s.2)

def Live (p : Program) (j : Nat) (x : Row) (a b : Bool) :=
  ∀k,Held x (tape p j k) 690 (wide a b)

theorem tapeLength (p : Program) (j n : Nat) : n≤(tape p j n).length := by
  induction n generalizing j with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tape,slot,List.length_append,List.length_append,count]
    have e := ih (j+1)
    omega

section
variable {x : Row} {a b c f : Bool} {p : Program} {j : Nat}
variable {u : Action} {ys : List Nat}

theorem execute (h : Held x (commands u++ys) 690 (wide a b)) :
    run (frame x 51) 8 11=a ∧ frame x 579 517=effect u a b ∧
    Held (frame x 660) ys 690 (wide b (effect u a b)) := by
  cases u with
  | supply c f =>
    obtain ⟨e,_,l,r⟩ := admit (c:=c) (f:=f) h
    exact ⟨e,l,r⟩
  | controlled c f =>
    obtain ⟨e,_,l,r⟩ := accept (m:=.front) (c:=c) (f:=f) h
    exact ⟨e,l,r⟩
  | parity c f =>
    obtain ⟨e,_,l,r⟩ := accept (m:=.rear) (c:=c) (f:=f) h
    exact ⟨e,l,r⟩
  | gate g => exact Gate.generated (g:=g) h

theorem Live.openSlot (h : Live p j x a b) (k : Nat) :
    Held x (commands (p j).1++(Gate.waitFor (p j).2++tape p (j+1) k)) 690 (wide a b) := by
  have t := h (k+1)
  rw [tape,slot,List.append_assoc] at t
  exact t

theorem Live.left (h : Live p j x a b) (i : Int) (hi : i<0) :
    x i=code (tape p j (-i).toNat) i :=
  (h (-i).toNat).tape i (by have := tapeLength p j (-i).toNat;omega) hi

theorem Live.pin (h : Live p j x a b) : frame x 45 11=a := by
  have t := h.openSlot 0
  cases e : (p j).1 with
  | gate g =>
    rw [e,commands] at t
    exact Gate.read t
  | supply c f =>
    rw [e,commands,offer,Stream.left,List.append_assoc,List.append_assoc] at t
    exact ((Lamp.first t) 11 (by decide)).symm.trans (by cases a <;> rfl)
  | controlled c f =>
    rw [e,commands,control,Stream.left,List.append_assoc,List.append_assoc] at t
    exact ((Lamp.first t) 11 (by decide)).symm.trans (by cases a <;> rfl)

  | parity c f =>
    rw [e,commands,parity,Stream.left,List.append_assoc,List.append_assoc] at t
    exact ((Lamp.first t) 11 (by decide)).symm.trans (by cases a <;> rfl)

theorem Live.emit (h : Live p j x a b) : run (frame x 51) 8 11=a :=
  (execute (h.openSlot 0)).1

theorem Live.port (h : Live p j x a b) : frame x 579 517=effect (p j).1 a b :=
  (execute (h.openSlot 0)).2.1

theorem Live.stored (h : Live p j x a b) : frame x 660 518=effect (p j).1 a b :=
  ((execute (h.openSlot 0)).2.2.data 518 (by decide)).symm.trans (Gate.cell ..)

theorem Live.advance (h : Live p j x a b) :
    Live p (j+1) (frame x (660+300*(p j).2)) b (effect (p j).1 a b) := by
  intro k
  rw [frame_add]
  exact Gate.retain (execute (h.openSlot k)).2.2

variable {m : Mode}

theorem Live.input (h : Live p j x a b) (e : (p j).1=feed m c f) : frame x 330 11=c := by
  have t := h.openSlot 0
  rw [e,feedCode,List.append_assoc] at t
  exact (arrived t).2.1

theorem Live.write (h : Live p j x a b) (e : (p j).1=feed m c f) (v : Bool) :
    let y := put (frame x 330) 11 v
    frame y 249 517=output m f a b v ∧ Live p (j+1) (frame y (330+300*(p j).2)) b (output m f a b v) := by
  have get (k : Nat) :
      frame (put (frame x 330) 11 v) 249 517=output m f a b v ∧ Held (frame (put (frame x 330) 11 v) 330)
      (Gate.waitFor (p j).2++tape p (j+1) k) 690 (wide b (output m f a b v)) := by
    have t := h.openSlot k
    rw [e,feedCode,List.append_assoc] at t
    exact continueAt (arrived t).2.2 v
  refine ⟨(get 0).1,?_⟩
  intro k
  rw [frame_add]
  exact Gate.retain (get k).2

theorem Live.fresh (h : Live p j x a b) (e : (p j).1=.supply c f) : frame x 330 11=c :=
  h.input (m:=.copy) (c:=c) (f:=f) e

theorem Live.inject (h : Live p j x a b) (e : (p j).1=.supply c f) (v : Bool) :
    let y := put (frame x 330) 11 v
    frame y 249 517=xor v f ∧ Live p (j+1) (frame y (330+300*(p j).2)) b (xor v f) :=
  h.write (m:=.copy) (c:=c) (f:=f) e v

end

variable (p : Program) (a b : Bool) (tail : Row)
theorem splitTape (j n k : Nat) :
    tape p j (n+k)=tape p j n++tape p (j+n) k := by
  induction n generalizing j with
  | zero => simp [tape]
  | succ n ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+n=j+(n+1) by omega]

theorem installed (r : Nat) :
    Held (base p a b tail) (plain 225++tape p 0 r) 710 (start a b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (plain 225++tape p 0 r)
      (tape p (0+r) k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (plain 225++tape p 0 k)
      (tape p (0+k) r) i
      (by have := tapeLength p 0 k;rw [List.length_append];unfold k at *;omega) hi
    rw [List.append_assoc,← splitTape] at u v
    rw [Nat.add_comm k r] at v
    rw [base,if_pos hi,west]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem inputs : row p a b tail 209=a ∧ row p a b tail 219=b := selected a b

theorem only (u v : Bool) (i : Int) (h : i≠209) (k : i≠219) :
    row p a b tail i=row p u v tail i := by
  simp only [row,shift,base]
  split
  · rfl
  split
  · exact (isolated a b _ (by omega) (by omega)).trans
      (isolated u v _ (by omega) (by omega)).symm
  rfl

theorem exterior (i : Int) (h : 698≤i) : row p a b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem active (j : Nat) : Live p j (frame (base p a b tail) (3*phase p j))
    (state p a b j).1 (state p a b j).2 := by
  induction j with
  | zero => exact fun k => (installed p a b tail k).pass (safePlain 225) (loaded a b)
  | succ j ih =>
    rw [phase,show 3*(phase p j+220+100*(p j).2)=3*phase p j+(660+300*(p j).2) by omega,
      frame_add,state]
    exact ih.advance

theorem increasing (j k : Nat) : phase p j+k≤phase p (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc j k 1,phase]
    omega

theorem periodic (startAt period : Nat) (d : 0<period)
    (repeats : ∀j,startAt≤j → p (j+period)=p j) : eventuallyRepeats (row p a b tail) := by
  have same (j k : Nat) (h : startAt≤j) : tape p (j+period) k=tape p j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [tape,tape,repeats j h,show j+period+1=j+1+period by omega,ih _ (by omega)]
  have pos := increasing p startAt period
  apply half_period (39*phase p (startAt+period)) (39*phase p startAt)
    (57*(phase p (startAt+period)-phase p startAt))
    (-12-57*(phase p (startAt+period):Int)) (by omega)
  intro i l
  let k := i+12+57*(phase p (startAt+period):Int)
  have neg : k<0 := by unfold k;omega
  have u := (active p a b tail (startAt+period)).left k neg
  have v := (active p a b tail startAt).left k neg
  rw [same _ _ (Nat.le_refl _)] at u
  rw [frame] at u v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

end Rule30.DrumEast.Lamp.Stream
