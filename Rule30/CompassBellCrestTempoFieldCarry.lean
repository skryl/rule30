import Rule30.CompassBellCrestTempoFieldDuoRun
import Rule30.HiddenTilePineLift

/-! An input bit chooses one of two fixed strings. The old
selector is never used in that choice. After 1100 ticks a
488-cell strip is available for both Queue launch windows and
the gate. The higher continuation was arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below put rise)
open Rule30.HiddenTile.Turn (Prefix)

def primer (b : Bool) : Nat :=
  if b then 0xc9e946f396c87e66e6d1d3e1b0d049cc86da113513d67aee34439e4ef9d0144b627c422d2ec60b611bc01a9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f
  else 0xb72307ad8c4c63fbff0aa812532a44d2b587406179eed82d8e2c711ecd05bb0bfe6b4dd6beb85bf468aeca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f

def image (a b : Bool) : Nat :=
  if a then
    if b then 0xe4172f362510ab4a82a0c34cd6279653638515454213036fca239546f090ec050fefbbb11847ced1c57e0b55cd4698c71301281fada9a38904573ebfbf
    else 0x9fd411a527d9674249ab20d4690546e426ce857d988a3fcfab3be69253e78caad4e492924094138c69b142dcb7286d7b537d7b2ae72e8ce107903fe687
  else
    if b then 0x6645c189b457943b3172b23673251bade5cfa0629cfdd425c39e38e92e04addab983ee08d9a43d9c8f3201b897637b011af4abf9d9b68aa52236a2d9e2
    else 0x15c539debe290b90ac0282e4922a062f705a68b9eea157aa2e942877336ef664204661b3296e75d6c640e81a6a184678d332d49c610c3e65218907e6ea

def grow (b : Bool) (u : Prefix) (t : Nat) : Nat → Prefix
  | 0 => u
  | n+1 => rise (grow b u t n) ((primer b).testBit (t+n))

def groups (a b : Bool) : Nat → Prefix
  | 0 => (1,a.toNat)
  | n+1 => match groups a b n with | (k,v) => grow b (k,v) (20*n) 20

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 15000 in
theorem checked (a b : Bool) : 488≤(groups a b 55).1 ∧
    (groups a b 55).2%2^488=image a b := by
  cases a <;> cases b <;> decide +kernel

def push (j : Int) (b : Bool) : Nat → Row → Row
  | 0,y => y
  | n+1,y => push j b n (put (j-↑n) ((primer b).testBit n) y)

variable {x y : Row} {a b : Bool} {j : Int} {u : Prefix} {n : Nat}

theorem travel (h : Below x j (push j b n y)) (p : Rule30.HiddenTile.Pine.Band x j u) :
    Below (run x n) (j-↑n) y ∧ Rule30.HiddenTile.Pine.Band (run x n) (j-↑n) (grow b u 0 n) := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact ⟨h,p⟩
  | succ n ih =>
    rw [push] at h
    obtain ⟨r,z⟩ := ih h
    rw [run,grow,Nat.zero_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨r.restore,r.grow z⟩

theorem combine (b : Bool) (u : Prefix) (t n m : Nat) :
    grow b u t (n+m)=grow b (grow b u t n) (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,grow,ih,grow,Nat.add_assoc]

theorem grouped (a b : Bool) (n : Nat) : groups a b n=grow b (1,a.toNat) 0 (20*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,combine,Nat.zero_add,←ih,groups]

theorem arrival (v : x j=a) (g : Below x j (push j b 1100 y)) :
    Below (run x 1100) (j-1100) y ∧ Strip (run x 1100) (j-1100) 488 (image a b) := by
  have p : Rule30.HiddenTile.Pine.Band x j (1,a.toNat) := by
    intro i hi
    change i<1 at hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,v]
    cases a <;> decide
  obtain ⟨r,z⟩ := travel g p
  have q := grouped a b 55
  rw [show 20*55=1100 by decide] at q
  rw [←q] at z
  have f := checked a b
  exact ⟨r,Strip.trim z f.1 f.2⟩

theorem shield (i : Int) (b : Bool) (n : Nat) (y : Row) :
    push i b (n+1) y (i-1)=false := by
  induction n generalizing y with
  | zero =>
    rw [push,push,Int.natCast_zero,Int.sub_zero,Rule30.HiddenTile.Pine.put,if_neg (by omega),
      show (i-1-(i-2)).toNat=1 by omega]
    cases (primer b).testBit 0 <;> decide
  | succ n ih => rw [push,ih]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
