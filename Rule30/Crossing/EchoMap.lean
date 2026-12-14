import Rule30.Crossing.EchoOutput

/-!
Route either value of a physical sender to an independently chosen
fourteen-cell state. The route uses four instructions of total width
94 in 58 ticks. The last two instructions are ordinary terminal steps.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

abbrev Table := Pair × Pair

def choose (p : Table) (v : Bool) := if v then p.2 else p.1

private def words : Table → Nat × Nat
  | ((false,false),(false,false)) => (0x82497a,0x1a9)
  | ((false,false),(false,true)) => (0x829a51,0x215)
  | ((false,false),(true,false)) => (0x8283d3,0xf44b)
  | ((false,false),(true,true)) => (0x82c1ef,0xf44b)
  | ((false,true),(false,false)) => (0x829aac,0x215)
  | ((false,true),(false,true)) => (0x8283fa,0xd3)
  | ((false,true),(true,false)) => (0x82df2a,0x3e6364)
  | ((false,true),(true,true)) => (0x82df2a,0x249364)
  | ((true,false),(false,false)) => (0x8286c8,0xf44b)
  | ((true,false),(false,true)) => (0x82c1ea,0x3e6364)
  | ((true,false),(true,false)) => (0x2a27d7,0x68)
  | ((true,false),(true,true)) => (0x828019,0x78)
  | ((true,true),(false,false)) => (0x82df2f,0xf44b)
  | ((true,true),(false,true)) => (0x82c1ea,0x249364)
  | ((true,true),(true,false)) => (0x828014,0x78)
  | ((true,true),(true,true)) => (0x8283fa,0x78)

def first (p : Table) : Op := ⟨15,24,(words p).1,0⟩
def middle (p : Table) : Op := ⟨13,22,(words p).2,0⟩

private structure Segment where
  n : Nat
  word : Nat
  route : Nat

private structure Trace where
  a : Segment
  b : Segment
  d : Segment
  ending : Nat

private def cuts : Nat → List Bool
  | 1 => [false,false,true,false,true,true,true]
  | 2 => [false,false,true,true,false,true,true]
  | 3 => [false,false,true,true,true,false,true]
  | 4 => [false,false,true,true,true,true,false]
  | 5 => [false,true,false,false,true,true,true]
  | 6 => [false,true,false,true,true,false,true]
  | 7 => [false,true,true,true,true]
  | 8 => [true,false,true,true,false,false,true]
  | 9 => [true,false,true,true,false,true,false]
  | 10 => [true,false,true,true,true]
  | 11 => [true,false,true,true,true,false,false]
  | 12 => [true,true,false,false,true,true,false]
  | 13 => [true,true,false,true,true]
  | 14 => [true,true,true,false,true]
  | 15 => [true,true,true,true,false]
  | _ => [true,true,true,true,true]

private def trace : Table → Bool → Trace
  | ((false,false),(false,false)), false => ⟨⟨10,0x2cd,0⟩,⟨15,0x26ef,10⟩,⟨18,0x1886f,0⟩,0⟩
  | ((false,false),(false,false)), true => ⟨⟨6,0x15,0⟩,⟨12,0x6ef,14⟩,⟨17,0x1886f,0⟩,0⟩
  | ((false,false),(false,true)), false => ⟨⟨11,0x76a,0⟩,⟨13,0xc2f,7⟩,⟨15,0x86f,1⟩,2⟩
  | ((false,false),(false,true)), true => ⟨⟨8,0xe2,8⟩,⟨13,0x1af,13⟩,⟨16,0x786f,0⟩,0⟩
  | ((false,false),(true,false)), false => ⟨⟨12,0x322,0⟩,⟨15,0x6d6f,7⟩,⟨19,0xe86f,0⟩,0⟩
  | ((false,false),(true,false)), true => ⟨⟨8,0xcf,0⟩,⟨13,0x1dbe,7⟩,⟨16,0x32fe,6⟩,0⟩
  | ((false,false),(true,true)), false => ⟨⟨11,0xe2,0⟩,⟨13,0xd6f,7⟩,⟨19,0xe86f,0⟩,0⟩
  | ((false,false),(true,true)), true => ⟨⟨8,0xef,11⟩,⟨12,0x63e,7⟩,⟨14,0x1dbe,0⟩,0⟩
  | ((false,true),(false,false)), false => ⟨⟨11,0x7e2,0⟩,⟨13,0x1af,7⟩,⟨16,0x786f,0⟩,0⟩
  | ((false,true),(false,false)), true => ⟨⟨8,0x6a,8⟩,⟨13,0xc2f,14⟩,⟨15,0x86f,1⟩,2⟩
  | ((false,true),(false,true)), false => ⟨⟨12,0x306,0⟩,⟨16,0xe2af,15⟩,⟨20,0x3786f,0⟩,0⟩
  | ((false,true),(false,true)), true => ⟨⟨8,0xea,0⟩,⟨13,0xeaf,14⟩,⟨16,0x786f,0⟩,0⟩
  | ((false,true),(true,false)), false => ⟨⟨11,0x56a,0⟩,⟨13,0x146f,10⟩,⟨16,0x786f,0⟩,0⟩
  | ((false,true),(true,false)), true => ⟨⟨10,0xe7,0⟩,⟨14,0x5be,7⟩,⟨16,0x32fe,3⟩,0⟩
  | ((false,true),(true,true)), false => ⟨⟨11,0x56a,0⟩,⟨15,0xa6f,10⟩,⟨17,0xb86f,0⟩,4⟩
  | ((false,true),(true,true)), true => ⟨⟨10,0xe7,0⟩,⟨14,0x4fe,7⟩,⟨16,0xc5be,0⟩,6⟩
  | ((true,false),(false,false)), false => ⟨⟨12,0x7cf,0⟩,⟨13,0x1dbe,7⟩,⟨16,0x32fe,6⟩,0⟩
  | ((true,false),(false,false)), true => ⟨⟨8,0x22,9⟩,⟨12,0xd6f,14⟩,⟨19,0xe86f,0⟩,0⟩
  | ((true,false),(false,true)), false => ⟨⟨11,0xe7,0⟩,⟨14,0x5be,7⟩,⟨16,0x32fe,3⟩,0⟩
  | ((true,false),(false,true)), true => ⟨⟨8,0xea,11⟩,⟨13,0x146f,7⟩,⟨16,0x786f,0⟩,0⟩
  | ((true,false),(true,false)), false => ⟨⟨7,0x1e,0⟩,⟨12,0xcbe,7⟩,⟨12,0xefe,0⟩,0⟩
  | ((true,false),(true,false)), true => ⟨⟨7,0x2e,0⟩,⟨12,0xcbe,7⟩,⟨12,0xefe,0⟩,0⟩
  | ((true,false),(true,true)), false => ⟨⟨12,0x112,0⟩,⟨15,0x62be,7⟩,⟨17,0x32fe,5⟩,0⟩
  | ((true,false),(true,true)), true => ⟨⟨9,0x6a,0⟩,⟨13,0xe3e,7⟩,⟨17,0x9dbe,0⟩,12⟩
  | ((true,true),(false,false)), false => ⟨⟨11,0x56f,0⟩,⟨15,0x763e,10⟩,⟨17,0x9dbe,0⟩,12⟩
  | ((true,true),(false,false)), true => ⟨⟨10,0xe2,0⟩,⟨13,0xd6f,7⟩,⟨19,0xe86f,0⟩,0⟩
  | ((true,true),(false,true)), false => ⟨⟨11,0xe7,0⟩,⟨14,0x4fe,7⟩,⟨16,0xc5be,0⟩,6⟩
  | ((true,true),(false,true)), true => ⟨⟨8,0xea,11⟩,⟨14,0xa6f,7⟩,⟨17,0xb86f,0⟩,4⟩
  | ((true,true),(true,false)), false => ⟨⟨12,0x11a,0⟩,⟨13,0xe3e,14⟩,⟨17,0x9dbe,0⟩,12⟩
  | ((true,true),(true,false)), true => ⟨⟨9,0x62,0⟩,⟨13,0x2be,7⟩,⟨12,0x2fe,0⟩,3⟩
  | ((true,true),(true,true)), false => ⟨⟨12,0x306,0⟩,⟨16,0xe23e,15⟩,⟨19,0x35dbe,0⟩,0⟩
  | ((true,true),(true,true)), true => ⟨⟨8,0xea,0⟩,⟨13,0xe3e,14⟩,⟨17,0x9dbe,0⟩,12⟩

private def Pass (o : Op) (n a w z k : Nat) :=
  elapsed (cuts k) = o.ticks ∧
  check w z (o.width+n) (join 1 o.width o.bits a) (cuts k) = true

private def Valid (p : Table) (v : Bool) :=
  let h := trace p v
  let t := choose p v
  Pass (first p) 6 (Switch.packet true v) h.a.n h.a.word h.a.route ∧
  Pass (middle p) h.a.n h.a.word h.b.n h.b.word h.b.route ∧
  Pass terminal h.b.n h.b.word h.d.n h.d.word h.d.route ∧
  Pass terminal h.d.n h.d.word 14 (code t.1 t.2) h.ending

private theorem tests : ∀ a b c d v : Bool, Valid ((a,b),(c,d)) v := by
  unfold Valid Pass
  decide +kernel

private theorem valid (p : Table) (v : Bool) : Valid p v :=
  tests p.1.1 p.1.2 p.2.1 p.2.2 v

theorem safe_first (p : Table) : Protected (first p) := by
  let bs := if p.1.1 && !p.1.2 && p.2.1 && !p.2.2 then [false,true,true,true,true,false,false]
    else [true,true,true,true,true]
  apply protects (bs:=bs)
  · unfold bs;split <;> rfl
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p
  unfold bs
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem safe_middle (p : Table) : Protected (middle p) := by
  apply protects (bs:=[true,true,true,true,false]) (by rfl)
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem safe_final : Protected terminal :=
  protects (bs:=[false,true,false,true,true,true,false]) (by decide) (by decide +kernel)

variable {x : Row} {v : Bool} {p : Table}

private theorem passed {o : Op} {a n w z k : Nat} (cmd : o.Present x)
    (h : Has x 0 n a) (t : Pass o n a w z k) : Has (o.turn x) 0 w z := by
  rw [Connect.turn_eq]
  exact moved cmd h t.1 t.2

def progress (x : Row) (p : Table) := (middle p).turn ((first p).turn x)
def relay (x : Row) (p : Table) := terminal.turn (terminal.turn (progress x p))

def Present (x : Row) (p : Table) :=
  (first p).Present x ∧ (middle p).Present ((first p).turn x) ∧
  terminal.Present (progress x p) ∧ terminal.Present (terminal.turn (progress x p))

theorem Present.route (h : Present x p) (b : Switch.bank x true v) :
    State (relay x p) (choose p v) := by
  have z := valid p v
  have a := passed h.1 b z.1
  have e := passed h.2.1 a z.2.1
  have d := passed h.2.2.1 e z.2.2.1
  exact passed h.2.2.2 d z.2.2.2

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
