import Rule30.CompassQueueHalfSource

/-!
Represent the two nonempty appendants of Half by units A (false)
and B (true). Their lengths are two and four. The regular initial
pass may produce an arbitrary sequence of these units.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open Queue.Half (hit target program tape pairs)
abbrev Bits := List Bool

def write : Bool → Bits
  | false => [false,true]
  | true => [true,false,false,false]

def expand : Bits → Bits
  | [] => []
  | a::w => write a ++ expand w

def marks (i : Fin 4) (w : Bits) := hit i (expand w)

theorem attach (w v : Bits) : expand (w++v)=expand w++expand v := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,expand,ih,expand,List.append_assoc]

theorem left (n : Nat) : expand (List.replicate n false)=pairs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,expand,ih];rfl

theorem right (n : Nat) : expand (List.replicate n true)=tape n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,expand,ih];rfl

def emit (i : Fin 4) (b : Bool) := if b then program.rules i else []

theorem read (i : Fin 4) (b : Bool) (w : Bits) :
    hit i (b::w) ↔ (i=2 ∧ b=true) ∨ hit (i+1) (w++emit i b) := by
  have e : CTS.next (⟨i,b::w⟩ : CTS.Config program)=⟨(i+1:Fin 4),w++emit i b⟩ := by
    cases b
    · rw [emit];simp; rfl
    rfl
  constructor
  · rintro ⟨_|n,h⟩
    · exact .inl ⟨h.1,Option.some.inj h.2⟩
    rw [iterateSource,e] at h
    exact .inr ⟨n,h⟩
  rintro (⟨rfl,rfl⟩|⟨n,h⟩)
  · exact ⟨0,rfl,rfl⟩
  refine ⟨n+1,?_⟩
  rw [iterateSource,e]
  exact h

theorem pending (w : Bits) : marks 0 (false::w) ↔ marks 2 w := by
  change hit 0 (false::true::expand w) ↔ hit 2 (expand w)
  rw [read,show emit 0 false=[] from rfl,List.append_nil,read,
    show emit (0+1) true=[] from rfl,List.append_nil]
  simp only [show (0+1:Fin 4)=1 from rfl,show (1+1:Fin 4)=2 from rfl,
    show (0:Fin 4)≠2 by decide,show (1:Fin 4)≠2 by decide,false_and,false_or]

theorem pair (w : Bits) : marks 0 (false::false::w) ↔ marks 0 (w++[true]) := by
  rw [pending]
  change hit 2 (false::true::expand w) ↔ hit 0 (expand (w++[true]))
  rw [read,show emit 2 false=[] from rfl,List.append_nil,read,attach]
  simp only [show (2+1:Fin 4)=3 from rfl,show (3+1:Fin 4)=0 from rfl,
    show (3:Fin 4)≠2 by decide,Bool.false_eq_true,false_and,and_false,false_or]
  rfl

theorem block (w : Bits) : marks 0 (true::w) ↔ marks 0 (w++[false]) := by
  change hit 0 (true::false::false::false::expand w) ↔ hit 0 (expand (w++[false]))
  rw [read,attach]
  simp only [List.cons_append]
  rw [read,show emit (0+1) false=[] from rfl,List.append_nil,
      read,show emit (0+1+1) false=[] from rfl,List.append_nil,
      read,show emit (0+1+1+1) false=[] from rfl,List.append_nil]
  simp only [show (0:Fin 4)≠2 by decide,Bool.false_eq_true,false_and,and_false,false_or]
  rfl

theorem conflict (w : Bits) : marks 0 (false::true::w) :=
  (pending _).mpr ⟨0,rfl,rfl⟩

theorem one (w : Bits) : marks 1 w ↔ false∈w := by
  induction w with
  | nil => exact iff_of_false (Queue.Half.blank _) (by simp)
  | cons b w ih =>
    cases b with
    | false =>
      change hit 1 (false::true::expand w) ↔ _
      rw [read,show emit 1 false=[] from rfl,List.append_nil]
      exact ⟨fun _ => by simp,fun _ => .inr ⟨0,rfl,rfl⟩⟩
    | true =>
      change hit 1 (true::false::false::false::expand w) ↔ _
      rw [read,show emit 1 true=[] from rfl,List.append_nil,
        read,show emit (1+1) false=[] from rfl,List.append_nil,
        read,show emit (1+1+1) false=[] from rfl,List.append_nil,
        read,show emit (1+1+1+1) false=[] from rfl,List.append_nil]
      simp only [show (1:Fin 4)≠2 by decide,Bool.false_eq_true,false_and,and_false,false_or,
        List.mem_cons,Bool.false_eq_true]
      exact ih

theorem threeA (w : Bits) : marks 3 (false::w) := by
  change hit 3 (false::true::expand w)
  rw [read,show emit 3 false=[] from rfl,List.append_nil,read]
  refine .inr (.inr ?_)
  have a := (one (w++[false])).mpr (by simp)
  rw [marks,attach] at a
  exact a

theorem threeB (w : Bits) : marks 3 (true::w) ↔ marks 3 (w++[true]) := by
  change hit 3 (true::false::false::false::expand w) ↔ hit 3 (expand (w++[true]))
  rw [read,attach]
  simp only [List.cons_append]
  rw [read,show emit (3+1) false=[] from rfl,List.append_nil,
      read,show emit (3+1+1) false=[] from rfl,List.append_nil,
      read,show emit (3+1+1+1) false=[] from rfl,List.append_nil]
  simp only [show (3:Fin 4)≠2 by decide,Bool.false_eq_true,false_and,and_false,false_or]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
