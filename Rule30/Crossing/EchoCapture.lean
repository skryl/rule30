import Rule30.Crossing.EchoOrbit

/-!
Both bits survive a transfer. An early control c is retained alongside
the interpreted late writes L,R. The received second bit is
(NOT L) OR ((NOT c) AND R). For the ordinary late pair this is b.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)
open Double (change)

inductive Instr where
  | stay
  | lower
  | swap
  | upper
  | merge
  deriving DecidableEq, Repr

def act : Instr → Pair → Pair
  | .stay, s => s
  | .lower, (c,b) => (c,b ^^ !c)
  | .swap, (c,b) => (b,c)
  | .upper, (c,b) => (c,b ^^ c)
  | .merge, (c,b) => (c,b || !c)

def capture (c a b : Bool) : Pair := (c,!a || (!c && b))

def read (s : Pair) (l r : Bool) := capture s.1 (Path.value s ^^ l) (s.2 ^^ r)

@[simp] theorem natural (s : Pair) : read s false false = s := by
  obtain ⟨c,b⟩ := s
  cases c <;> cases b <;> rfl

def bits : Instr → Nat
  | .stay => 0xeb0db2
  | .lower => 0xf8eafc
  | .swap => 0xf8eae5
  | .upper => 0xf8a18c
  | .merge => 0xf8a193

def start (g : Instr) : Op := ⟨17,24,bits g,0⟩

private def flags : Instr → Nat × Nat × Nat × Nat
  | .stay => (39,55,6,54)
  | .lower => (55,39,6,22)
  | .swap => (32,48,26,14)
  | .upper => (54,38,57,13)
  | .merge => (39,55,42,30)

def word (g : Instr) (s : Pair) :=
  let f := flags g
  if s.1 then (if s.2 then f.2.2.2 else f.2.2.1) else (if s.2 then f.2.1 else f.1)

def send (x : Row) (l r : Bool) := atSite (front (edit x l r) 12) (-24)

theorem safe (g : Instr) : Protected (start g) :=
  protects (bs:=[false,true,true,true,true,true,false]) (by rfl) (by cases g <;> decide +kernel)

theorem clean_send (x : Row) (g : Instr) : send x false false = (start g).turn x := by
  rw [send,edit,Double.unchanged,second,←combine,Connect.turn_eq];rfl

theorem protected_send (x : Row) (g : Instr) (l r : Bool) :
    Same (send x l r) ((start g).turn x) 0 := by
  intro j hj
  rw [←clean_send,send,send,atSite,atSite]
  apply light_cone
  intro i _ hi
  rw [edit,edit,Double.unchanged]
  exact (Double.same _ l r i (by omega)).symm

private def mask (l r : Bool) := (l.toNat <<< 24) ^^^ (r.toNat <<< 28)
private def raw (g : Instr) (s : Pair) (k : Nat) :=
  evolve (join 1 38 (join 1 24 (bits g) (code s.1 s.2)) k) 5

private theorem mark : ∀ l r : Bool, ∀ i : Fin 30, (mask l r).testBit i.val =
    ((decide (i.val=24) && l) ^^ (decide (i.val=28) && r)) := by decide +kernel

private theorem verified (g : Instr) : ∀ c b l r : Bool, ∀ i : Fin 4,
    agree 6 (evolve (raw g (c,b) i.val ^^^ mask l r) 12)
      (word g (read (c,b) l r)) = true := by
  cases g <;> decide +kernel

variable {x : Row} {s : Pair} {g : Instr}

theorem sent (h : State x s) (cmd : (start g).Present x) (l r : Bool) :
    Has (send x l r) 0 6 (word g (read s l r)) := by
  have p : Has x (-24) (24+14) (join 1 24 (bits g) (code s.1 s.2)) :=
    Has.append cmd (by rw [show -(24:Int)+↑(24:Nat)=0 by omega];exact h)
  let f (i : Nat) := x (-24+↑(38:Nat)+i)
  have u : Has x (-24+↑(38:Nat)) 2 (pack f 2) := by
    intro i hi
    simp [pack_bit,hi,f]
  let k : Fin 4 := ⟨pack f 2,pack_lt _ _⟩
  have e : Has (edit x l r) (-24) 30 (raw g s k.val ^^^ mask l r) := by
    have q := (p.append u).after (m:=30) 5 (by decide)
    intro i hi
    rw [Nat.testBit_xor,mark _ _ ⟨i,hi⟩,raw]
    change ((evolve (join 1 (24+14) (join 1 24 (bits g) (code s.1 s.2)) (pack f 2)) 5).testBit i ^^ _) = _
    rw [q i hi,edit,change,Switch.tap,Switch.tap,second,front]
    simp [show (-24+(i:Int)=0) ↔ i=24 by omega,show (-24+(i:Int)=4) ↔ i=28 by omega,
      Bool.xor_assoc]
    congr 1;omega
  have z := (e.after (m:=6) 12 (by decide)).replace
    (m:=6) (b:=word g (read s l r)) (by decide) (verified g s.1 s.2 l r k)
  intro i hi
  rw [z i hi,send,atSite,front]
  congr 1;omega

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
