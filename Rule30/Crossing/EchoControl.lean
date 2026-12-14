import Rule30.Crossing.EchoPort

/-!
A transition system on four states with an arbitrary input alphabet.
The controller is read as two individual physical cells. The first
selects the second. The timing is uniform across letters and data.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

variable {α : Type}

def blocks (f : α → Map) : List α → List Instr
  | [] => []
  | a::as => block (f a) ++ blocks f as

def scan (f : α → Map) (s : Pair) : List α → Pair
  | [] => s
  | a::as => scan f (f a s) as

def atLetter (x : Row) (n : Nat) := stage x (13*n)

def observe (x : Row) (n : Nat) : Pair :=
  let k := 1950*n
  let j := -(1170:Int)*n
  let c := run x k (j+4)
  (c,run x (k+5) (j+5+site c) ^^ c)

theorem physical (x : Row) (n : Nat) : raw (atLetter x n) = observe x n := by
  rw [raw,second,atLetter,stage,Connect.local_eq,←combine]
  have a : atSite (front x (150*(13*n))) (-240*↑(13*n)) 4 =
      run x (1950*n) (-(1170:Int)*n+4) := by
    rw [atSite,front];congr 1 <;> omega
  rw [a,observe]
  rw [atSite,front]
  congr 3 <;> omega

theorem blocks_length (f : α → Map) (as : List α) : (blocks f as).length=13*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [blocks,List.length_append,ih,block_length,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem blocks_append (f : α → Map) (as bs : List α) :
    blocks f (as++bs) = blocks f as ++ blocks f bs := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,blocks,ih,blocks,List.append_assoc]

theorem blocks_action (f : α → Map) (s : Pair) (as : List α) :
    execute s (blocks f as) = scan f s as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => rw [blocks,append,block_action,ih,scan]

variable {x y : Row} {s : Pair} {gs : List Instr} {f : α → Map}

theorem Ready.scan (as : List α) (h : Ready x s (blocks f as ++ gs) y) :
    Ready (atLetter x as.length) (Live.scan f s as) gs y := by
  have q := Ready.reach (blocks f as) h
  rw [blocks_action,blocks_length] at q
  exact q

theorem Ready.observe (as : List α) (h : Ready x s (blocks f as ++ gs) y) :
    Live.observe x as.length = Live.scan f s as := by
  rw [←physical,reads (Ready.scan as h).2]

def input (f : α → Map) (s : Pair) (as : List α) := seed s (blocks f as)

theorem backgrounds (f : α → Map) (s : Pair) (as : List α) :
    (∀ i : Int, i < stop (13*as.length) →
      input f s as (i-2661) = input f s as i ∧ input f s as i = ground i) ∧
    (∀ i : Int, 13 < i → input f s as i = false) := by
  rw [←blocks_length f]
  exact fixed_tails s _

theorem after (f : α → Map) (s : Pair) (as bs : List α) :
    Ready (atLetter (input f s (as++bs)) as.length) (scan f s as) (blocks f bs) ground := by
  have q := initial s (blocks f (as++bs)) ground
  rw [blocks_append] at q
  rw [input,seed,blocks_append]
  exact Ready.scan as q

theorem measured (f : α → Map) (s : Pair) (as bs : List α) :
    observe (input f s (as++bs)) as.length = scan f s as := by
  rw [←physical,reads (after f s as bs).2]

/-- Two diagnostic replacements select any of four states. All later
input symbols are faithfully processed on the modified orbit. -/
theorem diagnostic (f : α → Map) (s : Pair) (as : List α) (a : α)
    (bs cs : List α) (t : Pair) :
    let x := atLetter (input f s (as++a::(bs++cs))) as.length
    let u := scan f s as
    raw x = u ∧ raw (onward x t.2) = (t.2,u.1) ∧ raw (both x t) = t ∧
    altered x u = stage x 13 ∧
    observe (altered x t) bs.length = scan f (f a t) bs ∧
    Same (atLetter (altered x t) bs.length) (chain (blocks f cs) ground) 0 := by
  have h := after f s as (a::(bs++cs))
  rw [blocks,blocks_append] at h
  have d := h.adaptive t
  have e := h.altered t
  exact ⟨d.1,d.2.2.1,d.2.2.2.2.1,h.unmodified,Ready.observe bs e,(Ready.scan bs e).1⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
