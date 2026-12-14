import Rule30.NandFuseBank

/-!
A second packet set for the same geometry. All eight old triples
are available. The two independently preloaded controls both flip
on tick 287. The next two updates implement a Toffoli target using
the resulting three physical outputs.
-/
namespace Rule30.NandFuse.Array.Triples
open Packet Plan.Packed Stride
set_option maxRecDepth 28000
set_option maxHeartbeats 20000000

local instance (p : Three → Prop) [∀ c, Decidable (p c)] :
    Decidable (∀ c, p c) :=
  decidable_of_iff (∀ x y z : Bool, p ⟨x,y,z⟩)
    ⟨fun h c => h c.p c.q c.r,fun h x y z => h ⟨x,y,z⟩⟩

private def tiles (s : String) : Nat :=
  s.toList.foldr (fun c tail =>
    if c = 'A' then join 1 14 12365 tail else join 1 20 820045 tail) 0

def write (c : Three) : Three := ⟨c.p ^^ !c.q,!c.q,!c.r⟩
def old (v : Three) : Three := ⟨v.p ^^ v.q,!v.q,!v.r⟩

theorem encode_all (v : Three) : write (old v) = v := by
  decide +revert +kernel

def packet : Three → Nat
  | ⟨false,false,false⟩ => tiles "ABABBAABAABABABBAABBBAAAAAAABB"
  | ⟨false,false,true⟩ => tiles "ABAABABBABABAAABABBBAAAAAAABBB"
  | ⟨false,true,false⟩ => tiles "ABABABABBAAABAAAABAABBABAAABBB"
  | ⟨false,true,true⟩ => tiles "AAAABABABBABABBABAAAABABAAABBB"
  | ⟨true,false,false⟩ => tiles "ABAAABAABBABABBAAABAABBABAAABB"
  | ⟨true,false,true⟩ => tiles "AAAAABABABABBAAABAAABBBBAAABBB"
  | ⟨true,true,false⟩ => tiles "AAAAABABBABABBAAABAAABBBBAAABB"
  | ⟨true,true,true⟩ => tiles "AAAAABAABABBAABBBAAABBBBAAAABB"

def path : Three → List Bool
  | ⟨false,false,false⟩ => parse "3133333111311133311313131331331333333333133133131333131311333333333311313113131113313133331333131111333331333331311113111133311133"
  | ⟨false,false,true⟩ => parse "31333331113111311131113331131313133133133333333313313313133313131133333333333113113331113313113111331333333331331333333111113333"
  | ⟨false,true,false⟩ => parse "3133333111311131113111333113131313333133113331133333133133133113113113331311113331333133331133333311131333313131133111113131131313131333"
  | ⟨false,true,true⟩ => parse "3133333111311131113111333113131313333133113331133333131331311331333333333331313131313333333313331311133333331133331331333333"
  | ⟨true,false,false⟩ => parse "31333331113111333113131313333133113331133333133133133113113113331311113331333133331333313311331311311131313131113333311131331113333131"
  | ⟨true,false,true⟩ => parse "3133333111311131113111333113131313333133113333333331131333313313133313133331133313333133131333333113131331313333333313133333"
  | ⟨true,true,false⟩ => parse "31333331113111333113131313333133113333333331131333313313133313133331133313333133131333333113131331313333333313133333313131"
  | ⟨true,true,true⟩ => parse "31333331113111333113131313313313333311133131333111333333133331333331333333113133331311131133333313113333331311333331131311111133"

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n-loss ((a >>> (n-6)) &&& 63)
    (498+m) :: cuts m (evolve (a &&& ones n) 3) k

def machine : Machine Three Bool where
  width := 498
  ticks := 324
  size := 4
  command := fun c => packet (write c)
  state := fun _ => 9
  act := fun _ _ => true
  lengths := fun c _ => cuts 502 (join 1 498 (packet (write c)) 9) 108

private def three (a b c : Three) :=
  machine.prepend a (machine.prepend b (machine.command c))

private theorem tiles_return (a b c : Three) :
    agree 1470 (evolve (three a b c) 12) (three a b c) = true := by
  decide +revert +kernel

/-- Each of the 27 short returns uses 24 sites of context.
The remaining 846 sites include the whole leading packet. -/
private theorem wire (a b c : Three) : machine.wireTest a b c = true := by
  let u := three a b c
  let s : Row := fun j => u.testBit j.toNat
  have start : Has s 0 1494 u := by intro i _;simp [s]
  have step : Has (run s 12) (0+↑(12:Nat)) 1470 u :=
    ((start.after (m:=1470) 12 (by decide)).replace (Nat.le_refl _) (tiles_return a b c))
  have all (n : Nat) (le : n ≤ 27) :
      Has (run s (12*n)) (0+↑(12*n:Nat)) (1494-24*n) u := by
    induction n with
    | zero => simpa [run] using start
    | succ n ih =>
      have g := (ih (by omega)).after (m:=1494-24*(n+1)) 12 (by omega)
      rw [← run_add,show (0:Int)+↑(12*n:Nat)+↑(12:Nat)=0+↑(12*(n+1):Nat) by omega] at g
      intro i hi
      rw [show 12*(n+1)=12*n+12 by omega] at g ⊢
      exact ((step i (by omega)).trans (start.after (m:=1470) 12 (by decide) i (by omega)).symm).trans (g _ hi)
  have head : Has s 0 498 (machine.command a) :=
    (Has.split (n:=498) (m:=996) (a:=machine.command a)
      (b:=machine.prepend b (machine.command c)) start).1
  change agree 498 (evolve u 324) (machine.command a) = true
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 498
  · have restored : Has (run s 324) (0+↑(324:Nat)) 846 u := all 27 (by decide)
    have eq := ((start.after (m:=498) 324 (by decide) i hi).trans
      (restored i (by omega)).symm).trans ((start i (by omega)).trans (head i hi).symm)
    simp [Nat.testBit_and,hi,eq]
  simp [Nat.testBit_and,hi]

theorem valid : machine.Valid := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact wire
  have gate : ∀ a c, machine.gateTest a c true = true := by decide +kernel
  exact fun a c _ => gate a c

def block (c : Three) := join 1 498 (packet (write c)) 9
def row286 (c : Three) := evolve (block c) 286
def word (v : Three) := 6 + v.p.toNat + 8*v.q.toNat + 16*v.r.toNat
def raw (w : Nat) : Three := ⟨w.testBit 0,w.testBit 3,w.testBit 4⟩

theorem staged (c : Three) :
    elapsed (path (write c)) = 286 ∧
    checkSteps (row286 c) 105 502 (block c) (path (write c)) = true ∧
    raw (row286 c >>> 94) = c ∧
    agree 9 (evolve (row286 c >>> 94) 1) (word (write c)) = true := by
  decide +revert +kernel

end Rule30.NandFuse.Array.Triples
