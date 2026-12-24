import Rule30.BobbinRelayRailTwinStageTurnGatedCommon

/-!
Keep all possible four-trit continuations of a certified inverse trace.
A trit uses two bits. A set of four-trit words uses one bit per code.
The parallel transitions are checked against all 81 singleton words and
both incoming bits, then lifted to general sets by inclusion.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def digit : Carry → Nat
  | cold => 0
  | warm => 1
  | hot => 2

def encode : Trace → Nat
  | [] => 0
  | a::v => digit a + 4*encode v

private def relabel (x k u v w y : Nat) :=
  (x &&& u) ||| ((x &&& v) <<< k) ||| ((x &&& w) <<< (2*k)) ||| ((x &&& y) >>> k)

/- Each layer applies Carry.next to one trit. The masks select the
unchanged codes and the displacements +1, +2 and −1 in that digit. -/
private def layer0 (x : Nat) := relabel x 1
    0x5555555555555555555555555555555555555555555555555555555555555555
    0x2222222222222222222222222222222222222222222222222222222222222222
    0x0
    0x0

private def layer1 (x : Nat) := relabel x 1
    0x0
    0x0
    0x1111111111111111111111111111111111111111111111111111111111111111
    0x6666666666666666666666666666666666666666666666666666666666666666

private def layer2 (x : Nat) := relabel x 4
    0x303030303030303030303030303030303030303030303030303030303030303
    0x30003000300030003000300030003000300030003000300030003000300030
    0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c
    0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc0

private def layer3 (x : Nat) := relabel x 16
    0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
    0xff00000000000000ff00000000000000ff00000000000000ff0000
    0xff00000000000000ff00000000000000ff00000000000000ff00
    0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff000000

private def layer4 (x : Nat) := relabel x 64
    0xffffffff000000000000000000000000ffffffff
    0xffffffff0000000000000000
    0xffffffff00000000
    0xffffffff00000000ffffffff000000000000000000000000

def full : Nat := 0x7770777077700000777077707770000077707770777

def except : Carry → Nat
  | cold => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | warm => 0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd
  | hot => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb

def tailSet (x : Nat) :=
  let a := (x ||| (x >>> 1) ||| (x >>> 2)) &&& 0x1111111111111111111111111111111111111111111111111111111111111111
  let b := (a ||| (a >>> 3)) &&& 0x303030303030303030303030303030303030303030303030303030303030303
  let c := (b ||| (b >>> 6)) &&& 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
  let d := (c ||| (c >>> 12)) &&& 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
  let e := (d ||| (d >>> 24)) &&& 0xffff000000000000ffff000000000000ffff000000000000ffff
  let f := (e ||| (e >>> 48)) &&& 0xffffffff000000000000000000000000ffffffff
  let g := (f ||| (f >>> 96)) &&& 0xffffffffffffffff
  g ||| (g <<< 64) ||| (g <<< 128)

def route (x : Nat) (b : Bool) :=
  layer4 (layer3 (layer2 (if b then layer1 x else layer0 x)))

def forced (x : Nat) : Option Carry :=
  if x &&& except cold = 0 then some cold else
  if x &&& except warm = 0 then some warm else
  if x &&& except hot = 0 then some hot else none

private def Sub (x y : Nat) := ∀k,x.testBit k=true → y.testBit k=true

variable {x y : Nat}

private theorem mono_or {v w : Nat} (h : Sub x y) (g : Sub v w) : Sub (x ||| v) (y ||| w) := by
  intro i
  simp only [Nat.testBit_or,Bool.or_eq_true]
  exact Or.imp (h i) (g i)

private theorem mono_and (h : Sub x y) (m : Nat) : Sub (x &&& m) (y &&& m) := by
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact And.imp (h i) id

private theorem mono_left (h : Sub x y) (m : Nat) : Sub (x <<< m) (y <<< m) := by
  intro i
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true]
  exact And.imp id (h _)

private theorem mono_right (h : Sub x y) (m : Nat) : Sub (x >>> m) (y >>> m) := by
  intro i
  simp only [Nat.testBit_shiftRight]
  exact h _

private theorem mono_layer (h : Sub x y) (k u v w z : Nat) :
    Sub (relabel x k u v w z) (relabel y k u v w z) :=
  mono_or (mono_or (mono_or (mono_and h _) (mono_left (mono_and h _) _))
    (mono_left (mono_and h _) _)) (mono_right (mono_and h _) _)

private theorem mono_route (h : Sub x y) (b : Bool) : Sub (route x b) (route y b) := by
  unfold route layer4 layer3 layer2 layer1 layer0
  apply mono_layer;apply mono_layer;apply mono_layer
  cases b <;> exact mono_layer h _ _ _ _ _

private theorem mono_tail (h : Sub x y) : Sub (tailSet x) (tailSet y) := by
  have a := mono_or (mono_or h (mono_right h 1)) (mono_right h 2)
  let next {i j : Nat} (e : Sub i j) (v w : Nat) :=
    mono_and (mono_or e (mono_right e v)) w
  unfold tailSet
  apply mono_or
  · apply mono_or
    · exact next (next (next (next (next (next (mono_and a _) _ _) _ _) _ _) _ _) _ _) _ _
    exact mono_left (next (next (next (next (next (next (mono_and a _) _ _) _ _) _ _) _ _) _ _) _ _) _
  exact mono_left (next (next (next (next (next (next (mono_and a _) _ _) _ _) _ _) _ _) _ _) _ _) _

private theorem single {i : Nat} (h : x.testBit i=true) : Sub (2^i) x := by
  intro j h'
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h'
  exact h' ▸ h

private def sym : Fin 3 → Carry
  | ⟨0,_⟩ => cold
  | ⟨1,_⟩ => warm
  | _ => hot

private theorem words {u : Trace} (l : u.length=4) :
    ∃a b c d,u=[sym a,sym b,sym c,sym d] := by
  have all (x : Carry) : ∃j,sym j=x := by
    cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  match u with
  | a::b::c::d::[] =>
    obtain ⟨a,rfl⟩ := all a
    obtain ⟨b,rfl⟩ := all b
    obtain ⟨c,rfl⟩ := all c
    obtain ⟨d,rfl⟩ := all d
    exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l

private theorem tables (a b c d e : Fin 3) (z : Bool) :
    let h := [sym a,sym b,sym c,sym d]
    let k := encode h
    full.testBit k=true ∧
    (route (2^k) z).testBit (encode (cross h z))=true ∧
    (tailSet (2^k)).testBit (encode [sym b,sym c,sym d,sym e])=true ∧
    ((except (sym e)).testBit k=false → sym e=sym a) := by
  decide +revert +kernel

theorem full_ok {u : Trace} (l : u.length=4) : full.testBit (encode u)=true := by
  obtain ⟨a,b,c,d,rfl⟩ := words l
  exact (tables a b c d 0 false).1

theorem route_ok {u : Trace} (l : u.length=4) (h : x.testBit (encode u)=true) (z : Bool) :
    (route x z).testBit (encode (cross u z))=true := by
  obtain ⟨a,b,c,d,rfl⟩ := words l
  exact mono_route (single h) z _ (tables a b c d 0 z).2.1

theorem tail_ok {u : Trace} (l : u.length=4) (h : x.testBit (encode u)=true) (q : Carry) :
    (tailSet x).testBit (encode (u.tail ++ [q]))=true := by
  obtain ⟨a,b,c,d,rfl⟩ := words l
  apply mono_tail (single h)
  cases q
  · exact (tables a b c d 0 false).2.2.1
  · exact (tables a b c d 1 false).2.2.1
  exact (tables a b c d 2 false).2.2.1

theorem forced_ok {u : Trace} (l : u.length=4) (h : x.testBit (encode u)=true)
    {q : Carry} (v : forced x=some q) : u=q::u.tail := by
  have e : x &&& except q=0 := by
    unfold forced at v
    split at v
    · cases v;assumption
    split at v
    · cases v;assumption
    split at v
    · cases v;assumption
    contradiction
  have t := congrArg (fun w : Nat => w.testBit (encode u)) e
  simp only [Nat.testBit_and,h,Bool.true_and,Nat.zero_testBit] at t
  obtain ⟨a,b,c,d,rfl⟩ := words l
  have g : q=sym a := by
    cases q
    · exact (tables a b c d 0 false).2.2.2 t
    · exact (tables a b c d 1 false).2.2.2 t
    exact (tables a b c d 2 false).2.2.2 t
  rw [g];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
