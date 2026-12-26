import Rule30.SuccinctComplexReader

/-! A concrete NOR circuit that prints low-first octets. Each digit
has a bank of fixed-width selectors. Only the final slot selection
has width depending on the matrix. -/
namespace Rule30.Succinct.Complex.Nor.Mux
open Complexity Complexity.Packed
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {σ : Type} [DecidableEq σ]

def bit (f : σ → Balanced.Op) (v : List Bool) (s : Option σ) :=
  read (spell (Binary.output f s)) (value v)

def seed (ss : List (Option σ)) (f : σ → Balanced.Op) (d : Nat) :=
  constants (d+3) ++ bank 3 d (fun x v => literal (d+3) (bit f v x)) (d+3+2) ss

def header (a : Nat) := 2 + a*width 3

omit [DecidableEq σ] in
theorem seedSize (ss : List (Option σ)) (f : σ → Balanced.Op) (d : Nat) :
    (seed ss f d).length=header ss.length := by
  rw [seed,List.length_append,bankSize]
  rfl

def circuit (ss : List (Option σ)) (f : σ → Balanced.Op) (s : List σ)
    (k : Nat) (gs : List (Low.Layer σ)) :=
  let d := depth k gs
  seed ss f d ++ drive ss s k gs 0 (d+3+header ss.length) (port 3 (d+3+2) ss)

def gates (a k r : Nat) := header a + steps a k r
def pin (d a k r : Nat) := d+3+gates a k r-1

theorem sizeOfCircuit (ss : List (Option σ)) (f : σ → Balanced.Op) (s : List σ)
    (k : Nat) (gs : List (Low.Layer σ)) :
    (circuit ss f s k gs).length=gates ss.length k gs.length := by
  unfold circuit
  dsimp only
  rw [List.length_append,seedSize,driveSize]
  rfl

theorem formula (a k r : Nat) :
    gates a k r+4=2+44*a+92*a*r+6*2^k := by
  have e := count k
  rw [gates,header,steps,show width 3=44 by rfl,show width 4=92 by rfl,
    Nat.mul_comm r,Nat.mul_assoc a,Nat.mul_comm 92 r,←Nat.mul_assoc a r,Nat.mul_assoc 92 a r]
  omega

theorem initialized (ss : List (Option σ)) (c : ∀x,x∈ss) (f : σ → Balanced.Op)
    (u v : List Bool) (l : v.length=3) (x : Option σ) :
    HoldsAt (visit (seed ss f u.length) (u++v)) (port 3 (u.length+3+2) ss x) (bit f v x) := by
  let h := u++v
  have a : h.length=u.length+3 := by simp [h,l]
  have b : Reads h u.length v := by
    have e := ((cut u v 0).mp (full h)).2
    rwa [Nat.zero_add] at e
  let h' := visit (constants h.length) h
  have d : h'.length=u.length+3+2 := by
    rw [show h'=visit (constants h.length) h from rfl,grow,a]
    rfl
  have g := fetch 3 u.length (fun z w => literal h.length (bit f w z)) ss x (c x) h' v l
    (keep (constants h.length) b) _ (known h _)
  rw [d,a] at g
  rw [seed,append]
  unfold h' at g
  rw [a] at g
  exact g

theorem one (ss : List (Option σ)) (c : ∀x,x∈ss) (f : σ → Balanced.Op)
    (s : List σ) (k : Nat) (gs : List (Low.Layer σ)) (u v : List Bool)
    (l : u.length=depth k gs) (j : v.length=3) :
    eval (circuit ss f s k gs) (pin (depth k gs) ss.length k gs.length) (u++v)=
      bit f v (follow s k gs u) := by
  let h := visit (seed ss f u.length) (u++v)
  have a : h.length=u.length+3+header ss.length := by
    rw [show h=visit (seed ss f u.length) (u++v) from rfl,grow,List.length_append,j,seedSize]
  have b : Reads h 0 u := keep _ ((cut u v 0).mp (full _)).1
  have t := respond ss c s k gs 0 _ _ h u b l (initialized ss c f u v j)
  rw [a,show u.length+3+header ss.length+steps ss.length k gs.length-1=
    pin u.length ss.length k gs.length by unfold pin gates;omega] at t
  rw [eval,circuit,←l]
  rw [append]
  exact t

theorem prints (ss : List (Option σ)) (c : ∀x,x∈ss) (f : σ → Balanced.Op)
    (s : List σ) (k : Nat) (gs : List (Low.Layer σ))
    (l : s.length≤2^k) (a : ∀g∈gs,g.length≤16) :
    rows (depth k gs+3) (circuit ss f s k gs) (pin (depth k gs) ss.length k gs.length)=
      letters ((Binary.Bottom.digits s k gs).map (Binary.output f)) := by
  rw [rows,split,List.map_flatMap,←digitOrder _ _ _ l a,letters,
    List.flatMap_map,List.flatMap_map]
  apply concat
  intro u h
  rw [List.map_map,←octets f (follow s k gs u)]
  apply List.map_congr_left
  intro v j
  exact one ss c f s k gs u v (digits _ u h) (digits _ v j)

end Rule30.Succinct.Complex.Nor.Mux
