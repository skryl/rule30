import Rule30.CompassBellCrestAligned

/-!
A depth-d example for the aligned compiler. Phase zero emits two
copies of its own one. Phases one through d move a single one to
the next phase. The final phase is marked and its one-bit rule
is deliberately not aligned.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Plan (Target)
open Pulse (Word)
open Aligned (colours shift children originPhase roots after)

def unit (n i : Nat) : Word :=
  List.replicate i false++true::List.replicate (n-i-1) false

def base (d : Nat) := unit (d+2) 0
def seed (d : Nat) (b : Bool) : Word := true::b::List.replicate d false

def rule (d i : Nat) :=
  if i=0 then base d++base d else if i=d+1 then [true] else unit (d+2) (i+1)

theorem full (n i : Nat) (l : i<n) : (unit n i).length=n := by
  rw [unit,List.length_append,List.length_cons,List.length_replicate,List.length_replicate]
  omega

theorem basic (d : Nat) : (base d).length=d+2 := full _ _ (by omega)

theorem size (d : Nat) (b : Bool) : (seed d b).length=d+2 := by
  simp [seed]

def table (d : Nat) : Target where
  prog := ⟨d+2,by omega,fun i => rule d i.val⟩
  mark := ⟨d+1,by change d+1<d+2;omega⟩
  width := 2*(d+2)
  expands := by omega
  fits := by
    intro i
    change (rule d i.val).length≤2*(d+2)
    have l : i.val<d+2 := i.isLt
    rw [rule]
    split
    · rw [List.length_append,basic];omega
    split
    · simp;omega
    rw [full _ _ (by omega)];omega

theorem aligned (d : Nat) : Aligned.Fits (table d) := by
  intro i e
  have l : i.val<d+2 := i.isLt
  have m : i.val≠d+1 := fun h => e (Fin.ext h)
  change (rule d i.val).length%(d+2)=0
  rw [rule,if_neg m]
  split
  · rw [List.length_append,basic,←Nat.two_mul,Nat.mul_mod_left]
  rw [full _ _ (by omega),Nat.mod_self]

theorem zeros (p : Target) (q : p.Phase) (n : Nat) :
    colours p q (List.replicate n false)=[] := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ];exact ih _

theorem atUnit (p : Target) (n i : Nat) (l : i<p.prog.size) :
    colours p (originPhase p) (unit n i)=[⟨i,l⟩] := by
  rw [unit,Aligned.split,zeros,List.nil_append,List.length_replicate,colours,
    if_pos rfl,zeros]
  have e : Aligned.shift p (originPhase p) i=⟨i,l⟩ := by
    apply Fin.ext
    change (0+i)%p.prog.size=i
    rw [Nat.zero_add,Nat.mod_eq_of_lt l]
  rw [e]

abbrev phase (d i : Nat) (l : i<d+2) : (table d).Phase := ⟨i,l⟩
abbrev zero (d : Nat) := originPhase (table d)

theorem twice (d : Nat) :
    children (table d) (zero d) (zero d)=[zero d,zero d] := by
  change colours _ _ (rule d 0)=_
  rw [rule,if_pos rfl,Aligned.split,basic,Aligned.still (table d) _ (d+2) (Nat.mod_self _)]
  unfold base zero
  rw [atUnit _ _ 0 (by change 0<d+2;omega)]
  rfl

theorem step (d i : Nat) (u : 0<i) (l : i<d+1) :
    children (table d) (zero d) (phase d i (by omega))=[phase d (i+1) (by omega)] := by
  change colours _ _ (rule d i)=_
  rw [rule,if_neg (by omega),if_neg (by omega)]
  exact atUnit _ _ _ _

def input (d : Nat) (b : Bool) := (table d).start (seed d b)

theorem initial (d : Nat) (b : Bool) :
    roots (table d) (input d b)=
      zero d::(if b then [phase d 1 (by omega)] else []) := by
  rw [roots,input,Target.start]
  dsimp only
  rw [Plan.erase_pack,seed,colours,if_pos rfl,colours,zeros]
  have q : (table d).inc (zero d)=phase d 1 (by omega) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (show 1<d+2 by omega)
  cases b
  · rfl
  exact congrArg (fun i => zero d::[i]) q

theorem alignedStart (d : Nat) (b : Bool) :
    after (table d) (input d b)=zero d := by
  rw [Aligned.sourcePhase,input,Target.start]
  dsimp only
  rw [Plan.erase_pack,size]
  exact Aligned.still (table d) _ (d+2) (Nat.mod_self _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
