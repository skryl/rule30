import Rule30.Crossing.EchoMachine

/-!
One 150-tick two-bit instruction. Independent edits to either late cell
affect only the interpreted input. Every command in the continuation
remains valid. The destination is preloaded to 11 at tick 137.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def load (g : Instr) (y : Row) := (start g).load (Train.load (program g) y)
def deliver (x : Row) (g : Instr) (l r : Bool) := Train.run (send x l r) (program g)
def advance (x : Row) := atSite (front x 150) (-240)

private def lead (g : Instr) : List Op := [bridge g,recover g,terminal,terminal,
  ⟨11,18,0x9370,0⟩,terminal,terminal,⟨18,30,0x3fbf53a9,0⟩]

def previous (x : Row) (g : Instr) (l r : Bool) :=
  before (Train.run (send x l r) (lead g))

variable {x y : Row} {s : Pair} {g : Instr}

theorem ordinary (x : Row) (g : Instr) : deliver x g false false = advance x := by
  rw [deliver,clean_send _ g,Train.geometry,Connect.turn_eq,Connect.local_eq,←combine,
    show Train.ticks (program g)=133 by cases g <;> rfl,
    show Train.width (program g)=216 by cases g <;> rfl]
  funext i
  rw [atSite,atSite,advance,atSite]
  change front x 150 (-24+(-216+i)) = _
  congr 1;omega

theorem preload (x : Row) (g : Instr) :
    previous x g false false = atSite (front x 137) (-240) := by
  rw [previous,clean_send _ g,before,Train.geometry,Connect.turn_eq,
    Connect.local_eq,←combine,Connect.local_eq,←combine,
    show Train.ticks (lead g)=118 by cases g <;> rfl,
    show Train.width (lead g)=192 by cases g <;> rfl]
  funext i
  unfold atSite
  change front x 137 (-24+(-192+(-24+i))) = _
  congr 1;omega

theorem supplied (h : Same x (load g y) 0) (l r : Bool) :
    (start g).Present x ∧ Train.present (send x l r) (program g) ∧
      Same (deliver x g l r) y 0 := by
  obtain ⟨m,u⟩ := Banks.loaded (safe g) (Train.load (program g) y)
  have c := Op.Present.other m h
  exact ⟨c,Train.supplied (verified g) (fun i hi => (protected_send x g l r i hi).trans
    (((safe g) c h i hi).trans (u i hi)))⟩

theorem restored (h : Same x (load g y) 0) : Same (advance x) y 0 := by
  rw [←ordinary x g]
  exact (supplied h false false).2.2

private theorem before_full (h : terminal.Present x) : Switch.bank (before x) true true := by
  have q := (h.after (m:=6) 2 (by decide)).replace (m:=6)
    (b:=Switch.packet true true) (by decide) (by decide +kernel)
  intro i hi
  rw [q _ hi,before,atSite,front]
  congr 1;change -(24:Int)+_+_=_;omega

set_option maxRecDepth 4000 in
theorem branch (h : Same x (load g y) 0) (z : State x s) (l r : Bool) :
    pair (edit x l r) (Path.value s ^^ l) (s.2 ^^ r) ∧
    Has (send x l r) 0 6 (word g (read s l r)) ∧
    Switch.bank (previous x g l r) true true ∧
    State (deliver x g l r) (act g (read s l r)) ∧
    Same (deliver x g l r) y 0 := by
  obtain ⟨m,a,b⟩ := supplied h l r
  have d := sent z m l r
  exact ⟨z.edited l r,d,before_full a.2.2.2.2.2.2.2.2.1,completed a d,b⟩

theorem moves (h : Same x (load g y) 0) (z : State x s) :
    Switch.bank (atSite (front x 137) (-240)) true true ∧
    State (advance x) (act g s) ∧ Same (advance x) y 0 := by
  have q := (branch h z false false).2.2
  rw [ordinary,preload,natural] at q
  exact q

/-- The late site carrying the second bit is chosen by the first bit.
At c=true the site carries its negation. At c=false it carries b. -/
def site (c : Bool) : Int := if c then 0 else 4

def flip (x : Row) (c : Bool) := edit x c (!c)
def replaced (x : Row) (g : Instr) (c : Bool) := deliver x g c (!c)
def toggle (s : Pair) : Pair := (s.1,!s.2)

theorem single (x : Row) (c : Bool) (j : Int) :
    flip x c j = (second x j ^^ decide (j = site c)) := by
  cases c <;> simp [flip,edit,Double.change,Switch.tap,site]

theorem carrier (z : State x s) : second x (site s.1) = (s.2 ^^ s.1) := by
  obtain ⟨c,b⟩ := s
  cases c
  · simpa [site] using z.late.2
  simpa [site,Path.value] using z.late.1

theorem forced (h : Same x (load g y) 0) (z : State x s) :
    State (replaced x g s.1) (act g (toggle s)) ∧ Same (replaced x g s.1) y 0 := by
  have a := (branch h z s.1 (!s.1)).2.2.2
  rw [show read s s.1 (!s.1) = toggle s by
    obtain ⟨c,b⟩ := s;cases c <;> cases b <;> rfl] at a
  exact a

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
