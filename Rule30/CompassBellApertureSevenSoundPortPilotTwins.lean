import Rule30.CompassBellApertureSevenSoundPortPilot

/-! A halving comparison whose mismatch shifts the subsequent
control by one physical symbol and empties the queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
open Compass.Pulse (Word)

def bead : Word := [true,false,false,false,false,false]
def gap : Word := [false,false,true,false,false,false]
def stop : Word := [false,false,false,false,true,false]

def program : CTS.Program where
  size := 12
  positive := by decide
  rules i := match i.val with
    | 2 | 8 => gap
    | 4 => [false]
    | 6 => bead
    | 10 => stop
    | _ => []

def units : Nat → Word
  | 0 => []
  | m+1 => bead++units m

def bar (m n : Nat) := (units m++gap)++units n
def tape (m n : Nat) := bar m n++stop
def extra (m n : Nat) := bar m n++[false]

theorem unitsAdd (m n : Nat) : units (m+n)=units m++units n := by
  induction m with
  | zero => simp [units]
  | succ m ih => rw [Nat.succ_add,units,ih,units,List.append_assoc]

theorem length (m : Nat) : (units m).length=6*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [units,List.length_append,ih,show bead.length=6 from rfl];omega

theorem size (m n : Nat) : (tape m n).length=6*(m+n+2) := by
  simp only [tape,bar,List.length_append,length,show gap.length=6 from rfl,
    show stop.length=6 from rfl]
  omega

theorem pending (m n : Nat) : tape m n≠[] := by
  intro h
  have e := size m n
  rw [h,List.length_nil] at e
  omega

theorem notEmpty (m n : Nat) : extra m n≠[] := by simp [extra]

def emit (k : Nat) := Latch.Scan.emitted program (3*k)

theorem transfer (k : Nat) (b : Bool) (w : Word) :
    emit k (b::w)=production program (3*k) b++emit (k+1) w := by
  rw [emit,Latch.Scan.emitted,emit,Nat.mul_succ]

theorem phaseEq {i j : Nat} (e : i%12=j%12) (w : Word) : emit i w=emit j w := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have z : phase program (3*i)=phase program (3*j) := by
      apply Fin.ext
      change 3*i/3%12=3*j/3%12
      omega
    rw [transfer,transfer,ih (i:=i+1) (j:=j+1) (by omega)]
    simp only [production,z]

theorem joined (k : Nat) (u v : Word) :
    emit k (u++v)=emit k u++emit (k+u.length) v := by
  induction u generalizing k with
  | nil => simp [emit,Latch.Scan.emitted]
  | cons a u ih =>
    rw [List.cons_append,transfer,transfer,ih,List.length_cons,
      show k+1+u.length=k+(u.length+1) by omega,List.append_assoc]

structure Reads (i : Nat) (u : Word) (j : Nat) (v : Word) : Prop where
  target : (i+u.length)%12=j
  writes : emit i u=v

theorem Reads.join {i j k : Nat} {u v a b : Word}
    (h : Reads i u j v) (g : Reads j a k b) : Reads i (u++a) k (v++b) := by
  constructor
  · rw [List.length_append]
    have := h.target
    have := g.target
    omega
  rw [joined,h.writes,phaseEq (i:=i+u.length) (j:=j) (by have := h.target;omega),g.writes]

theorem first : Reads 0 bead 6 [] := ⟨rfl,rfl⟩
theorem second : Reads 6 bead 0 bead := ⟨rfl,rfl⟩
theorem sepLeft : Reads 0 gap 6 gap := ⟨rfl,rfl⟩
theorem sepRight : Reads 6 gap 0 gap := ⟨rfl,rfl⟩
theorem matchEnd : Reads 6 stop 0 stop := ⟨rfl,rfl⟩
theorem mismatch : Reads 0 stop 6 [false] := ⟨rfl,rfl⟩

theorem left (m : Nat) : Reads 0 (units (2*m)) 0 (units m) := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,units,units,units]
    exact first.join (second.join ih)

theorem right (m : Nat) : Reads 6 (units (2*m)) 6 (units m) := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,units,units,units]
    exact second.join (first.join ih)

theorem oddUnits (m : Nat) : units (2*m+1)=units (2*m)++bead := by
  rw [unitsAdd];rfl

theorem equal (m n : Nat) (h : m%2=n%2) :
    Reads 0 (tape m n) 0 (tape (m/2) (n/2)) := by
  have a := left (m/2)
  rcases (by omega : (m=2*(m/2) ∧ n=2*(n/2)) ∨
    (m=2*(m/2)+1 ∧ n=2*(n/2)+1)) with ⟨u,v⟩|⟨u,v⟩
  · have g := (((a.join sepLeft).join (right (n/2))).join matchEnd)
    rw [←u,←v] at g
    exact g
  have g := ((((a.join first).join sepRight).join ((left (n/2)).join first)).join matchEnd)
  rw [←oddUnits,←oddUnits,←u,←v,List.append_nil,List.append_nil] at g
  exact g

theorem different (m n : Nat) (h : m%2≠n%2) :
    ∃r,Reads 0 (tape m n) 6 (extra (m/2) r) := by
  have a := left (m/2)
  rcases (by omega : (m=2*(m/2) ∧ n=2*(n/2)+1) ∨
    (m=2*(m/2)+1 ∧ n=2*(n/2))) with ⟨u,v⟩|⟨u,v⟩
  · have g := (((a.join sepLeft).join ((right (n/2)).join second)).join mismatch)
    rw [←oddUnits,←u,←v] at g
    have e : units (n/2)++bead=units (n/2+1) := by rw [unitsAdd];rfl
    rw [e] at g
    exact ⟨_,g⟩
  have g := ((((a.join first).join sepRight).join (left (n/2))).join mismatch)
  rw [←oddUnits,←u,←v,List.append_nil] at g
  exact ⟨_,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
