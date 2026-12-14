import Rule30.Crossing.EchoOperation

/-!
Every finite sequence of instructions is placed over the fixed period
2661 field. All four inputs share its entire left half-line. At the end
the two live bits pass to the infinite terminal circuit.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def chain : List Instr → Row → Row
  | [], y => y
  | g::gs,y => load g (chain gs y)

def execute (s : Pair) : List Instr → Pair
  | [] => s
  | g::gs => execute (act g s) gs

def stage (x : Row) (k : Nat) := atSite (front x (150*k)) (-240*k)

def Ready (x : Row) (s : Pair) (gs : List Instr) (y : Row) :=
  Same x (chain gs y) 0 ∧ State x s

def put (s : Pair) (y : Row) : Row := fun i =>
  if i<0 then y i else (code s.1 s.2).testBit i.toNat

def seed (s : Pair) (gs : List Instr) := put s (chain gs ground)

variable {x y : Row} {s : Pair} {g : Instr} {gs : List Instr}

theorem stage_zero (x : Row) : stage x 0 = x := by funext i;simp [stage,atSite,front,run]

theorem stage_one (x : Row) : stage x 1 = advance x := by
  rw [stage,advance];rfl

theorem stage_add (x : Row) (j k : Nat) : stage x (j+k) = stage (stage x j) k := by
  rw [stage,stage,stage,Connect.local_eq,←combine,Nat.mul_add]
  funext i
  rw [atSite,atSite,atSite]
  congr 1;omega

theorem append (s : Pair) (gs hs : List Instr) :
    execute s (gs ++ hs) = execute (execute s gs) hs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append,execute,ih,execute]

theorem chain_append (gs hs : List Instr) (y : Row) : chain (gs++hs) y = chain gs (chain hs y) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append,chain,chain,ih]

theorem right (s : Pair) (y : Row) (i : Int) (hi : 13 < i) : put s y i = false := by
  rw [put,if_neg (by omega)]
  obtain ⟨c,b⟩ := s
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show code c b < 2^14 by cases c <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem initial (s : Pair) (gs : List Instr) (y : Row) : Ready (put s (chain gs y)) s gs y := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [put,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Ready.step (h : Ready x s (g::gs) y) : Ready (advance x) (act g s) gs y := by
  have m := moves (g:=g) (y:=chain gs y) h.1 h.2
  exact ⟨m.2.2,m.2.1⟩

theorem Ready.flip (h : Ready x s (g::gs) y) :
    Ready (replaced x g s.1) (act g (toggle s)) gs y := by
  have m := forced (g:=g) (y:=chain gs y) h.1 h.2
  exact ⟨m.2,m.1⟩

theorem Ready.through (h : Ready x s gs y) :
    Same (stage x gs.length) y 0 ∧ State (stage x gs.length) (execute s gs) := by
  induction gs generalizing x s with
  | nil => rw [List.length_nil,stage_zero];exact h
  | cons g gs ih =>
    rw [List.length_cons,show gs.length+1=1+gs.length by omega,stage_add,stage_one]
    exact ih h.step

theorem Ready.reach (as : List Instr) (h : Ready x s (as++gs) y) :
    Ready (stage x as.length) (execute s as) gs y := by
  rw [Ready,chain_append] at h
  exact Ready.through (show Ready x s as (chain gs y) from h)

theorem reached (s : Pair) (as gs : List Instr) :
    Ready (stage (seed s (as++gs)) as.length) (execute s as) gs ground :=
  Ready.reach as (initial s _ _)

theorem end_state (s : Pair) (gs : List Instr) :
    Echo.Ready (stage (seed s gs) gs.length) (execute s gs).1 (execute s gs).2 :=
  (initial s gs ground).through

theorem consumes (h : Same x (chain gs y) 0) : Same (stage x gs.length) y 0 := by
  induction gs generalizing x with
  | nil => rw [List.length_nil,stage_zero];exact h
  | cons g gs ih =>
    rw [List.length_cons,show gs.length+1=1+gs.length by omega,stage_add,stage_one]
    exact ih (restored (g:=g) (y:=chain gs y) h)

theorem fixed (gs : List Instr) : Same (chain gs ground) ground (stop gs.length) := by
  induction gs with
  | nil => exact fun _ _ => rfl
  | cons g gs ih =>
    have a := restored (x:=chain (g::gs) ground) (g:=g) (y:=chain gs ground) (fun _ _ => rfl)
    rw [List.length_cons]
    exact shield (fun i hi =>
      (show Same (Waves.stage (chain (g::gs) ground) 3) (chain gs ground) 0 from a)
        i (by unfold stop at hi;omega) |>.trans (ih i hi))

theorem fixed_tails (s : Pair) (gs : List Instr) :
    (∀ i : Int, i < stop gs.length →
      seed s gs (i-2661) = seed s gs i ∧ seed s gs i = ground i) ∧
    (∀ i : Int, 13 < i → seed s gs i = false) := by
  have q := fixed gs
  refine ⟨?_,right s _⟩
  intro i hi
  have z : i< -1900 := by unfold stop at hi;omega
  rw [seed,put,put,if_pos (by omega),if_pos (by omega),q i hi,q (i-2661) (by omega),periodic i z]
  exact ⟨rfl,rfl⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
