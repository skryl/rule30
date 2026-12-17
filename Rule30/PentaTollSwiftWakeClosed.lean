import Rule30.PentaTollSwiftWakeJoin

/-!
A closed two-bit return. In the three-state cycle the NAND and XOR
emitted on consecutive ticks of site 5 become both operands of the
following addition. The sum of the two bits advances modulo three.
A second table increments two ordinary binary digits modulo four.
No future eastern data enter either stationary recurrence.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair)
open Transit.Front (Rays)
open Bounce.Pulse (gate5)
open Bounce.Pulse.Ripple (flagContacts)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

inductive Mode where
  | three
  | four

def next : Mode → Pair → Pair
  | .three, (q,b) => (q ^^ b, !(q && b))
  | .four, (q,b) => (!q, q ^^ b)

def modulus : Mode → Nat
  | .three => 3
  | .four => 4

def value : Mode → Pair → Nat
  | .three, (q,b) => q.toNat+b.toNat
  | .four, (q,b) => q.toNat+2*b.toNat

def digitsAt (m : Mode) (s : Pair) : Nat → Pair
  | 0 => s
  | k+1 => next m (digitsAt m s k)

def addr (s : Pair) := Key.burst.addr s
def dest (m : Mode) (s : Pair) := addr (next m s)
def program (m : Mode) : Toll.Program := fun _ => Key.burst.slot (dest m)
def states (m : Mode) (s : Pair) (k : Nat) := addr (digitsAt m s k)
def Ready (x : Row) (m : Mode) (s : Pair) := Toll.Ready x (program m) 0 (states m s 0)
def pairAt (x : Row) (k : Nat) := (run x (69537*k) 5,run x (69537*k) 4)

def row (m : Mode) (s : Pair) : Row := fun i =>
  if i<0 then Toll.supply (program m) 0 i else seed s.1 s.2 i

def input (m : Mode) (w : List Bool) := row m (w[0]?.getD false,w[1]?.getD false)
def machine (m : Mode) :=
  Diagonal.Packets.Spatial.encode (Toll.row (program m) (addr (false,false))) 69537 139074 17 (input m)

theorem periodic (m : Mode) (k : Nat) : Toll.Repeats (program m) k 1 :=
  ⟨by decide,fun _ _ => rfl⟩

theorem carries (m : Mode) (s : Pair) : Toll.Runs (program m) 0 (states m s) := by
  intro k x y h
  exact Key.burst.carries (dest m) (digitsAt m s k) h

theorem ready (m : Mode) (s : Pair) : Ready (row m s) m s := by
  constructor
  · intro i l
    rw [row,if_pos l]
  intro i l
  rw [row,if_neg (by omega),seed,install,if_neg (by omega),if_pos (by omega),
    show ((0:Int)+↑i).toNat=i by omega]
  rfl

theorem loaded (m : Mode) (s : Pair) : Loaded (row m s) s.1 s.2 := by
  intro i
  rw [row,if_neg (by omega)]
  exact layout _ _ _

theorem installed (m : Mode) (w : List Bool) : (machine m).row w=input m w := by
  have d := (periodic m 0).determined (carries m (false,false))
  apply d.encoded (m:=17) (f:=input m) w
  · intro i l
    rw [input,row,if_pos l,Toll.row,if_pos l]
  intro i l
  exact (loaded m _).empty _ (by omega)

theorem literal (m : Mode) (q b : Bool) : (machine m).row [q,b]=row m (q,b) :=
  installed m [q,b]

variable {x : Row} {m : Mode} {s : Pair}

theorem Ready.turn (h : Ready x m s) (k : Nat) :
    Toll.Ready (run x (69537*k)) (program m) k (states m s k) := by
  have g := Toll.Ready.after h (carries m s) k
  rwa [Nat.zero_add] at g

theorem Ready.read (h : Ready x m s) (k : Nat) : pairAt x k=digitsAt m s k := by
  have g := EyeLatch.read (q:=(digitsAt m s k).1) (b:=(digitsAt m s k).2) (h.turn k)
  exact Prod.ext g.2.1 g.1

theorem Ready.step (h : Ready x m s) (k : Nat) : pairAt x (k+1)=next m (pairAt x k) := by
  rw [h.read,h.read,digitsAt]

theorem Ready.west (h : Ready x m s) (k : Nat) : West (run x (69537*k)) := by
  intro i l
  have g := (h.turn (k+1)).base i l
  rw [Nat.mul_succ,run_add,(periodic m k).same] at g
  exact g.trans ((h.turn k).base i l).symm

theorem Ready.gates (h : Ready x m s) (k : Nat) :
    let t := 69537*k
    let q := run x t 5
    let b := run x t 4
    run x (t+1) 5=(!(q && b)) ∧ run x (t+2) 5=(q ^^ b) ∧
    run x (t+1) 2=(q && b) ∧ run x (t+2) 3=(!q) ∧ run x (t+4) 3=(!q && !b) := by
  let z := run x (69537*k)
  let p := digitsAt m s k
  have u : Five.Held z (Dense.load Key.burst.list
      (Key.burst.endTape (dest m) (Toll.gate (Toll.flight (Toll.supply (program m) (k+1))))))
      (Key.burst.addr (p.1,p.2)) := (h.turn k).installed
  rw [Key.list,Five.Device.tape_append] at u
  have a : run x (69537*k) 5=p.1 := congrArg Prod.fst (h.read k)
  have c : run x (69537*k) 4=p.2 := congrArg Prod.snd (h.read k)
  dsimp only
  simp only [run_add,a,c]
  have f := flagContacts u
  exact ⟨(gate5 u).1,(gate5 u).2,f.1,f.2.1,f.2.2.1⟩

theorem increment (m : Mode) (s : Pair) :
    value m (next m s)=(value m s+1)%modulus m := by
  obtain ⟨q,b⟩ := s
  cases m <;> cases q <;> cases b <;> decide

theorem Ready.count (h : Ready x m s) (k : Nat) :
    value m (pairAt x k)=(value m s+k)%modulus m := by
  induction k with
  | zero =>
    rw [h.read,digitsAt]
    obtain ⟨q,b⟩ := s
    cases m <;> cases q <;> cases b <;> decide
  | succ k ih =>
    rw [h.step,increment,ih,Nat.mod_add_mod,Nat.add_assoc]

/-- Both generated bits are reused on the next stationary turn.
The earlier output becomes site 4 and the later output site 5. -/
theorem transfer (h : Ready x .three s) (k : Nat) :
    let t := 69537*k
    run x (t+69537) 4=run x (t+1) 5 ∧ run x (t+69537) 5=run x (t+2) 5 := by
  have a := h.step k
  simp only [pairAt,Nat.mul_succ,next,Prod.mk.injEq] at a
  exact ⟨a.2.trans (h.gates k).1.symm,a.1.trans (h.gates k).2.1.symm⟩

theorem consume (h : Ready x .three s) (k : Nat) :
    let t := 69537*k
    let a := run x (t+1) 5
    let c := run x (t+2) 5
    run x (t+69537+1) 5=(!(c && a)) ∧ run x (t+69537+2) 5=(c ^^ a) := by
  have g := h.gates (k+1)
  dsimp only at g
  rw [Nat.mul_succ,(transfer h k).1,(transfer h k).2] at g
  exact ⟨g.1,g.2.1⟩

theorem binary (h : Ready x .four s) (k : Nat) :
    let t := 69537*k
    run x (t+69537) 4=run x (t+2) 5 ∧ run x (t+69537) 5=run x (t+2) 3 := by
  have a := h.step k
  simp only [pairAt,Nat.mul_succ,next,Prod.mk.injEq] at a
  exact ⟨a.2.trans (h.gates k).2.1.symm,a.1.trans (h.gates k).2.2.2.1.symm⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
