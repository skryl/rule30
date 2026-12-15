import Rule30.CompassBellApertureSevenShoalPass

/-!
A periodic western exterior in coordinates following the left rim of
a growing interval. The two rim digits carry the phase as their labels.
The sensor reads 001, 101 or 01, selected once for the whole table.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Time scanner datum marked Tape)
open Scan (Digit Line binary bit tag lag)

inductive Sensor
  | triple (left : Bool)
  | watch
  deriving DecidableEq

structure Field where
  west : Time → Row
  next : Time → Time
  moves : ∀ t i, step (west t) (i-1)=west (next t) i
  sensor : Sensor

variable (w : Field)

def Field.mode (v : Field) : Bool :=
  match v.sensor with
  | .triple a => a
  | .watch => false

def detector : Detector :=
  match w.sensor with
  | .triple a => ⟨1,[a,false,true],by simp⟩
  | .watch => ⟨1,[false,true],by simp⟩

def request (a b c : Bool) :=
  match w.sensor with
  | .triple x => (a==x) && !b
  | .watch => !a && (b || !c)

def message (b c : Bool) :=
  match w.sensor with
  | .triple _ => c
  | .watch => b

def query (s : Row) := request w (s 1) (s 2) (s 3)
def output (s : Row) := message w (s 2) (s 3)

theorem firing (s : Row) :
    (detector w).fires s ↔ query w s=true ∧ output w s=true := by
  cases g : w.sensor with
  | watch =>
    simp only [detector,query,output,message,request,g,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true']
    constructor
    · exact fun h => ⟨⟨h ⟨0,by decide⟩,Or.inl (h ⟨1,by decide⟩)⟩,h ⟨1,by decide⟩⟩
    rintro ⟨⟨a,_⟩,b⟩ ⟨j,h⟩
    change j<2 at h
    match j with
    | 0 => exact a
    | 1 => exact b
    | _+2 => omega
  | triple a =>
    simp only [detector,query,output,message,request,g,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
    constructor
    · exact fun h => ⟨⟨h ⟨0,by simp⟩,h ⟨1,by simp⟩⟩,h ⟨2,by simp⟩⟩
    rintro ⟨⟨p,q⟩,r⟩ ⟨j,h⟩
    change j<3 at h
    match j with
    | 0 => exact p
    | 1 => exact q
    | 2 => exact r
    | _+3 => omega

def store (x h : Bool) := binary (x ^^ (w.mode && h)) h
def load (z : Digit) := bit z ^^ (w.mode && tag z)

theorem read (x h : Bool) : load w (store w x h)=x ∧ tag (store w x h)=h := by
  simp only [store,load,Scan.read]
  cases x <;> cases h <;> cases w.mode <;> decide

def cell (_ : Twist.Command) (t : Time) (a b c : Digit) : Tape :=
  if !tag b && tag c then [datum (w.next t) (store w (w.west (w.next t) 0) true)]
  else if !tag a && tag b then
    [datum (w.next t) (store w (localRule (w.west t (-1)) (load w b) (load w c)) true)]
  else if tag b && !tag c && request w (load w a) (load w b) (load w c) then
    marked (message w (load w b) (load w c))
  else [datum 28 (store w (localRule (load w a) (load w b) (load w c)) (tag b))]

def profile : Well.Profile := ⟨cell w,fun _ => 28⟩
abbrev Device := Well.Engine (profile w)
def machine : Device w := Well.engine (profile w) Spring.swap

theorem period : (scanner (machine w)).program.size=260000 := by
  change Well.alphabet.length*8=260000
  rw [Well.alphabetLength]

theorem port (b : Bool) : (Well.port (machine w) b).val=b.toNat := by
  let t := scanner (machine w)
  change (t.position 0 (Well.Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

def line (s : Row) (d : Nat) : Line := fun i =>
  store w (s (↑i-↑d)) (decide (i≤d+2))

def labels (t : Time) : Stamp := fun i => if i<2 then t else 28

structure Window (t : Time) (s : Row) (d m : Nat) : Prop where
  short : d+6≤m
  west : ∀ i : Int,i≤0 → s (i-↑d)=w.west t i
  east : ∀ i : Int, ↑m-↑d-2≤i → s i=false

def write (t : Time) (s : Row) (d i : Nat) : Tape :=
  if i=d+3 ∧ query w s then marked (output w s)
  else [datum (labels (w.next t) i) (line w (step s) (d+1) i)]

def report (s : Row) (d n : Nat) : Well.Event :=
  if d+3<n ∧ query w s then some (output w s,false) else none

variable {w} {t : Time} {s : Row} {d m : Nat}

theorem Window.advance (h : Window w t s d m) : Window w (w.next t) (step s) (d+1) (m+2) := by
  refine ⟨by have := h.short;omega,?_,?_⟩
  · intro i l
    rw [←w.moves,step,step,show i-(↑(d+1:Nat):Int)-1=i-1-1-↑d by omega,
      show i-(↑(d+1:Nat):Int)=i-1-↑d by omega,show i-1-↑d+1=i-1+1-↑d by omega,
      h.west _ (by omega),h.west _ (by omega),h.west _ (by omega)]
  intro i l
  rw [step,h.east _ (by omega),h.east _ (by omega),h.east _ (by omega)]
  rfl

theorem Window.quiet (h : Window w t s d m) (i : Nat) (u : m≤i+2) :
    line w s d i=0 := by
  have := h.short
  rw [line,h.east _ (by omega),decide_eq_false (by omega : ¬i≤d+2),store]
  simp only [Bool.and_false,Bool.xor_false]
  rfl

theorem Window.localCell (h : Window w t s d m) (σ : Device w) (i : Nat) :
    result σ (labels t) (line w s d) i=write w t s d i := by
  let z := line w s d
  change cell w σ.gate (labels t i) (lag z 2 i) (lag z 1 i) (z i)=_
  cases i with
  | zero =>
    rw [write,if_neg (by omega)]
    simp only [cell,z,lag,line,Nat.not_succ_le_zero,if_false,read,
      decide_eq_true (Nat.zero_le _),Int.ofNat_zero,labels,if_pos (by decide : 0<2)]
    rw [h.advance.west 0 (by decide)]
    rfl
  | succ i =>
    cases i with
    | zero =>
      rw [write,if_neg (by omega)]
      simp only [cell,z,lag,line,if_pos (by decide : 1≤1),if_neg (by decide : ¬2≤1),
        read,decide_eq_true (by omega : 1≤d+2),decide_eq_true (by omega : 1-1≤d+2),
        labels,if_pos (by decide : 1<2)]
      rw [step,show (↑(1:Nat):Int)-↑(d+1:Nat)-1= -1-↑d by omega,h.west (-1) (by omega),
        show (↑(1:Nat):Int)-↑(d+1:Nat)+1=↑(1:Nat)-↑d by omega,
        show (↑(1:Nat):Int)-↑(d+1:Nat)=↑(1-1:Nat)-↑d by omega,
        decide_eq_true (by omega : 1≤d+1+2)]
      rfl
    | succ i =>
      rw [lag,lag,if_pos (by omega),if_pos (by omega),show i+1+1-2=i by omega,
        show i+1+1-1=i+1 by omega]
      simp only [cell,z,line,read,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_true_eq,decide_eq_false_iff_not,labels,if_neg (by omega : ¬i+1+1<2)]
      rw [if_neg (by omega),if_neg (by omega)]
      by_cases e : i+1+1=d+3
      · rw [show (↑i:Int)-↑d=1 by omega,show (↑(i+1:Nat):Int)-↑d=2 by omega,
          show (↑(i+1+1:Nat):Int)-↑d=3 by omega,write,line,
          show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)=2 by omega]
        simp [e,query,output,show i+1≤d+2 by omega,labels]
        rfl
      rw [if_neg (by omega),write,if_neg (by omega),line,step,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)-1=↑i-↑d by omega,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)+1=↑(i+1+1:Nat)-↑d by omega,
        show (↑(i+1+1:Nat):Int)-↑(d+1:Nat)=↑(i+1:Nat)-↑d by omega]
      simp only [show i+1+1≤d+1+2 ↔ i+1≤d+2 by omega,labels,if_neg (by omega : ¬i+1+1<2)]

end Rule30.Watched.Control.Seven.Edge.Shoal
