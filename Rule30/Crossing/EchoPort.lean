import Rule30.Crossing.EchoCompiler

/-!
Two successive swaps let the two data bits choose which physical
late site is used. A diagnostic copy can set either or both bits, one
site per swap. The selected state then controls a general transition.
No substitutions occur on the ordinary trajectory.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def raw (x : Row) : Pair := (x 4,second x (site (x 4)) ^^ x 4)

/-- Replace one late result. Only the chosen site is overwritten. -/
def setLate (x : Row) (b : Bool) : Row := fun i =>
  if i = site (x 4) then (b ^^ x 4) else second x i

def onward (x : Row) (b : Bool) := atSite (front (setLate x b) 145) (-240)
def both (x : Row) (t : Pair) := onward (onward x t.2) t.1

def block (f : Map) := Instr.swap :: Instr.swap :: compile f
def altered (x : Row) (t : Pair) := stage (both x t) 11

variable {x y : Row} {s : Pair} {gs : List Instr} {f : Map}

theorem reads (z : State x s) : raw x = s := by
  have h := z.bank.cells.2.2.2.2.1
  rw [raw,h,carrier z]
  simp

theorem same_site (x : Row) (b : Bool) (i : Int) (hi : i ≠ site (x 4)) :
    setLate x b i = second x i := if_neg hi

theorem selected (x : Row) (b : Bool) :
    setLate x b (site (x 4)) = (b ^^ x 4) := if_pos rfl

theorem real (z : State x s) : setLate x s.2 = second x := by
  have h := z.bank.cells.2.2.2.2.1
  funext i
  rw [setLate,h]
  split
  · rename_i e
    rw [e,carrier z]
  rfl

theorem real_flip (z : State x s) : setLate x (!s.2) = flip x s.1 := by
  have h := z.bank.cells.2.2.2.2.1
  funext i
  rw [setLate,h,single]
  by_cases eq : i = site s.1
  · rw [if_pos eq,eq,carrier z];cases s.1 <;> cases s.2 <;> rfl
  simp [eq]

theorem natural_swap (z : State x s) : onward x s.2 = advance x := by
  rw [onward,real z,second,←combine];rfl

private theorem replaced_swap (z : State x s) : onward x (!s.2) = replaced x .swap s.1 := by
  rw [onward,real_flip z,flip,replaced,deliver,Train.geometry,send,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite]
  change front _ 145 (-240+i) = front _ 145 (-24+(-216+i))
  congr 1;omega

theorem Ready.onward (h : Ready x s (.swap::gs) y) (b : Bool) :
    Ready (Live.onward x b) (b,s.1) gs y := by
  by_cases e : b=s.2
  · rw [e,natural_swap h.2]
    exact h.step
  rw [show b=(!s.2) by cases b <;> cases w : s.2 <;> simp_all,replaced_swap h.2]
  exact h.flip

theorem Ready.both (h : Ready x s (.swap::.swap::gs) y) (t : Pair) :
    Ready (Live.both x t) t gs y := (h.onward t.2).onward t.1

theorem Ready.ordinary (h : Ready x s (.swap::.swap::gs) y) :
    Live.both x s = stage x 2 := by
  have q := natural_swap h.step.2
  change Live.onward (advance x) s.1 = _ at q
  rw [Live.both,natural_swap h.2,q,show 2=1+1 by decide,stage_add,stage_one,stage_one]

theorem block_length (f : Map) : (block f).length=13 := rfl

theorem block_action (s : Pair) (f : Map) : execute s (block f) = f s := by
  rw [block,execute,execute,correct]
  rfl

theorem Ready.ordinary_block (h : Ready x s (block f++gs) y) :
    Ready (stage x 13) (f s) gs y := by
  have q := Ready.reach (block f) h
  rw [block_length,block_action] at q
  exact q

theorem Ready.altered (h : Ready x s (block f++gs) y) (t : Pair) :
    Ready (Live.altered x t) (f t) gs y := by
  change Ready x s (.swap::.swap::(compile f++gs)) y at h
  have q := Ready.reach (compile f) (h.both t)
  rw [compile_length,correct] at q
  exact q

theorem Ready.unmodified (h : Ready x s (block f++gs) y) : Live.altered x s = stage x 13 := by
  change Ready x s (.swap::.swap::(compile f++gs)) y at h
  rw [Live.altered,h.ordinary,←stage_add]

/-- The first read chooses one of two sites using c. At the second read,
the bit obtained from that site controls which site is used for c. -/
theorem Ready.adaptive (h : Ready x s (block f++gs) y) (t : Pair) :
    raw x = s ∧ site (x 4) = site s.1 ∧
    raw (Live.onward x t.2) = (t.2,s.1) ∧
    site (Live.onward x t.2 4) = site t.2 ∧
    raw (Live.both x t) = t ∧
    raw (Live.altered x t) = f t ∧
    Same (Live.altered x t) (chain gs y) 0 := by
  have q := h.altered t
  change Ready x s (.swap::.swap::(compile f++gs)) y at h
  have a := h.onward t.2
  exact ⟨reads h.2,congrArg site h.2.bank.cells.2.2.2.2.1,reads a.2,
    congrArg site a.2.bank.cells.2.2.2.2.1,reads (h.both t).2,reads q.2,q.1⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
