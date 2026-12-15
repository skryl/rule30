import Rule30.CompassBellApertureSevenHarborRail

/-!
Thirty-two allowed twelve-cell prefixes per state. The closure check
gives the unseen eastern neighbor both possible values at each tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Motion Store

def advance (t : Nat) : Nat → Motion.Program
  | 0 => []
  | n+1 => .pulse (clock t)::advance (t+1) n

def codes (b : Bool) : List Nat :=
  [0,1,2,4,6,8,10,14,16,18,20,23,25,26,30,32,
    33,34,36,38,40,42,46,48,50,52,54,55,56,57,58,62].map
    (fun z => 64*z+(if b then 42 else 54))

def accept (b : Bool) (x : Nat) := x%2^12∈codes b

def toggle (e : Bool) (x : Nat) : Nat := if e then x ^^^ 2^2 else x

private def tail (e b : Bool) (z : Nat) :=
  let t := Banks.expand 12 true [toggle e z]
  (Banks.expand 12 true t).all ((codes (!(b ^^ e))).contains ·)

private def valid (b : Bool) (z : Nat) :=
  !z.testBit 0 && z.testBit 1 && z.testBit 2==b && tail false b z && tail true b z

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
private theorem checked (b : Bool) :
    check 128 12 (valid b) (advance 0 13) ⟨12,codes b⟩=true := by
  cases b <;> decide +kernel

theorem cycle {x : Nat} {b : Bool} (h : accept b x) :
    let y := result (advance 0 13) x
    legal (advance 0 13) x=true ∧
      y.testBit 0=false ∧ y.testBit 1=true ∧ y.testBit 2=b ∧
      ∀ e, accept (!(b ^^ e)) (tick true (tick true (toggle e y))) := by
  let y := result (advance 0 13) x
  obtain ⟨l,m⟩ := sound (x:=x) (p:=⟨12,codes b⟩) h (checked b)
  change valid b (y%2^12)=true at m
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at m
  refine ⟨l,(initial y 12 0 (by decide)).trans m.1.1.1.1,
    (initial y 12 1 (by decide)).trans m.1.1.1.2,
    (initial y 12 2 (by decide)).trans m.1.1.2,?_⟩
  intro e
  have v : tail e b (y%2^12)=true := by cases e;exact m.1.2;exact m.2
  have q : toggle e y%2^12 ∈ [toggle e (y%2^12)] := by
    cases e
    · exact List.mem_singleton.mpr rfl
    apply List.mem_singleton.mpr
    change (y ^^^ 2^2)%2^12=y%2^12 ^^^ 2^2
    rw [Nat.xor_mod_two_pow]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp v _ (Banks.expanded (Banks.expanded q true) true))

end Rule30.Watched.Control.Seven.Edge.Harbor
