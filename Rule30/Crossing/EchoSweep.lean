import Rule30.Crossing.EchoBranch

/-!
An arbitrary word of two-way instructions. At each destination the
NAND of its actual inputs selects both inputs for the next destination.
The unmodified clock is 75 ticks with displacement -120 rays.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def tape : List Table → Row
  | [] => ground
  | p::ps => load p (tape ps)

def step (s : Pair) (p : Table) := choose p (value s)
def execute (s : Pair) : List Table → Pair
  | [] => s
  | p::ps => execute (step s p) ps

def stage (x : Row) (k : Nat) := atSite (front x (75*k)) (-120*k)
def Ready (x : Row) (s : Pair) (ps : List Table) :=
  Same x (tape ps) 0 ∧ State x s

def seed (s : Pair) (ps : List Table) : Row := fun i =>
  if i<0 then tape ps i else (code s.1 s.2).testBit i.toNat

variable {x y : Row} {s : Pair} {p : Table} {ps : List Table}

theorem stage_zero (x : Row) : stage x 0 = x := by funext i;simp [stage,atSite,front,run]

theorem stage_one (x : Row) : stage x 1 = advance x := by
  rw [stage,advance];rfl

theorem stage_add (x : Row) (j k : Nat) : stage x (j+k) = stage (stage x j) k := by
  rw [stage,stage,stage,Connect.local_eq,←combine,Nat.mul_add]
  funext i
  rw [atSite,atSite,atSite]
  congr 1;omega

theorem append (s : Pair) (ps qs : List Table) :
    execute s (ps ++ qs) = execute (execute s ps) qs := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,execute,ih,execute]

theorem initial (s : Pair) (ps : List Table) : Ready (seed s ps) s ps := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Ready.step (h : Ready x s (p::ps)) : Ready (advance x) (Path.step s p) ps := by
  have m := moves (p:=p) (y:=tape ps) h.1 h.2
  exact ⟨m.2.2,m.2.1⟩

theorem Ready.next (h : Ready x s (p::ps)) (v : Bool) :
    Ready (select x s p v) (choose p v) ps := by
  have m := forced (p:=p) (y:=tape ps) h.1 h.2 v
  exact ⟨m.2,m.1⟩

theorem Ready.through (as : List Table) (h : Ready x s (as ++ ps)) :
    Ready (stage x as.length) (execute s as) ps := by
  induction as generalizing x s with
  | nil => rw [List.length_nil,stage_zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add,stage_one]
    exact ih h.step

theorem reached (s : Pair) (as ps : List Table) :
    Ready (stage (seed s (as ++ ps)) as.length) (execute s as) ps :=
  Ready.through as (initial s _)

theorem next (s : Pair) (as : List Table) (p : Table) (ps : List Table) (v : Bool) :
    let x := stage (seed s (as ++ p::ps)) as.length
    let t := execute s as
    edit x (value t ^^ v) false 0 = v ∧
    (∀ i : Int, i ≠ 0 → edit x (value t ^^ v) false i = second x i) ∧
    Ready (select x t p v) (choose p v) ps :=
  ⟨set_late (reached _ _ _).2 v,same_late _ _ v,(reached _ _ _).next v⟩

theorem end_state (s : Pair) (ps : List Table) :
    Echo.Ready (stage (seed s ps) ps.length) (execute s ps).1 (execute s ps).2 := by
  have m := reached s ps []
  rw [List.append_nil] at m
  exact m

private theorem pair_consumed (p q : Table) (ps : List Table) :
    Same (stage (tape (p::q::ps)) 2) (tape ps) 0 := by
  have h := restored (x:=tape (p::q::ps)) (p:=p) (y:=tape (q::ps)) (fun _ _ => rfl)
  rw [show 2=1+1 by decide,stage_add,stage_one,stage_one]
  exact restored (p:=q) (y:=tape ps) h

private theorem last (p : Table) : Same (tape [p]) ground (stop 1) := by
  have h : Same (advance (tape [p])) ground 0 :=
    restored (x:=tape [p]) (p:=p) (y:=ground) (fun _ _ => rfl)
  have q (i : Nat) : Same (shift (advance (tape [p])) i) ground 0 := by
    induction i with
    | zero => rw [shift_zero];exact h
    | succ i ih => rw [shifted];exact turn ih
  have w : Waves.stage (tape [p]) 3 = shift (advance (tape [p])) 5 := by
    rw [Waves.stage,shift,advance,Connect.local_eq,←combine]
    funext i
    rw [atSite,atSite,atSite]
    change front _ 150 (-240+i)=front _ 150 (-120+(-120+i))
    congr 1;omega
  apply shield (n:=0)
  rw [w]
  exact fun i hi => q 5 i (by unfold stop at hi;omega)

def groups (ps : List Table) := (ps.length+1)/2

theorem fixed (ps : List Table) : Same (tape ps) ground (stop (groups ps)) := by
  match ps with
  | [] => exact fun _ _ => rfl
  | [p] => rw [show groups [p]=1 by simp [groups]];exact last p
  | p::q::rs =>
    have h := fixed rs
    have a := pair_consumed p q rs
    rw [show groups (p::q::rs)=groups rs+1 by simp [groups];omega]
    exact shield (fun i hi =>
      (show Same (Waves.stage (tape (p::q::rs)) 3) (tape rs) 0 from a)
      i (by unfold stop at hi;omega) |>.trans (h i hi))

theorem fixed_tails (s : Pair) (ps : List Table) :
    (∀ i : Int, i < stop (groups ps) →
      seed s ps (i-2661) = seed s ps i ∧ seed s ps i = ground i) ∧
    (∀ i : Int, 13 < i → seed s ps i = false) := by
  have q := fixed ps
  refine ⟨?_,?_⟩
  · intro i hi
    have z : i< -1900 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),q i hi,q (i-2661) (by omega),periodic i z]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  obtain ⟨c,b⟩ := s
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show code c b < 2^14 by cases c <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
