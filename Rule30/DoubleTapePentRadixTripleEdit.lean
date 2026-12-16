import Rule30.DoubleTapePentRadixTripleStart

/-! Seven choices of a single physical input site, all on the same
productive orbit. Each compares two unmodified Rule 30 runs with all
other cells fixed and specifies the complete set of alarm dates. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Hub (replace)

inductive Port
  | head | u | a | v | b | w | c
  deriving DecidableEq

namespace Port

def time : Port → Nat
  | .head => 60242
  | .u => 63323
  | .a => 64348
  | .v => 65364
  | .b => 66389
  | .w => 67405
  | .c => 68430

def site : Port → Int
  | .head => 4289
  | .u => 2863
  | .a => 2402
  | .v => 1921
  | .b => 1460
  | .w => 979
  | .c => 518

def old : Port → Bool
  | .head | .a | .c => true
  | _ => false

def returned : Port → Value
  | .head | .u | .a => 4
  | .v | .b => 2
  | .w | .c => 0

def extra : Port → Nat
  | .head | .u | .a => 0
  | .v | .b => 2
  | .w | .c => 1

def left (p : Port) := period-p.time
def date (p : Port) := p.left+anchor p.extra
def plain (p : Port) (x : Row) (m : Nat) := run (orbit x (base m)) p.time
def flip (p : Port) (x : Row) (m : Nat) := replace (p.plain x m) p.site (!p.old)

theorem soon (p : Port) : p.left≤16780 := by cases p <;> decide

theorem when (p : Port) (m : Nat) :
    period*(base m)+p.time+p.date=anchor (base m+1+p.extra) := by
  have a : p.time≤period := by cases p <;> decide
  unfold date left anchor period at *
  omega

theorem remaining (p : Port) (m r : Nat) :
    value rules (base m+1) p.returned r=4 ↔ p.extra≤r := by
  cases p
  · exact iff_of_true (stopped _ _) (Nat.zero_le _)
  · exact iff_of_true (stopped _ _) (Nat.zero_le _)
  · exact iff_of_true (stopped _ _) (Nat.zero_le _)
  · exact late m r
  · exact late m r
  · exact lost m r
  · exact lost m r

end Port

variable {x : Row}

theorem Live.active (g : Live x) (m : Nat) (p : Port) : p.plain x m p.site=p.old := by
  have h := (g.source m).round
  have k := h.inputs
  rw [phase0] at k
  obtain ⟨a,b,c⟩ := k
  have q := (g.chain m).1
  simp only [Prod.mk.injEq] at q
  obtain ⟨d,e,f⟩ := q
  cases p
  · exact h.scan.one.bit
  · exact a
  · exact d
  · exact b
  · exact e
  · exact c
  · exact f

theorem Live.one (g : Live x) (m : Nat) (p : Port) (j : Int) :
    p.flip x m j≠p.plain x m j ↔ j=p.site := by
  by_cases l : j=p.site
  · rw [l,Port.flip,replace,if_pos rfl,g.active]
    cases p <;> decide
  simp [Port.flip,replace,l]

theorem Live.edited (g : Live x) (m : Nat) (p : Port) :
    Ready (run (p.flip x m) p.left) rules (base m+1) p.returned := by
  have h := g.source m
  cases p
  · exact g.branch m false
  · have q := (h.dataU true).2.2.2
    rw [phase0] at q
    exact q
  · have q := (h.round.writeA false).2
    rw [phase0] at q
    exact q
  · have q := (h.dataV true).2.2
    rw [phase0] at q
    exact q
  · have q := h.round.writeB true
    rw [phase0] at q
    exact q
  · have q := (h.dataW true).2
    rw [phase0] at q
    exact q
  have q := h.round.writeC false
  rw [phase0] at q
  exact q

theorem Live.alarm (g : Live x) (m : Nat) (p : Port) :
    Alarm (p.flip x m) p.date := schedule (g.edited m p) p.soon (p.remaining m)

theorem Live.plain (g : Live x) (m : Nat) (p : Port) :
    Quiet (p.plain x m) := by
  rw [Port.plain,orbit,←run_add]
  exact g.quiet _

theorem experiment :
    ∃e : Encoding,(∀s,Loaded (e.row (word s)) s) ∧
      ∀m p,let x := e.row (word 0)
        (∀j,Port.flip p x m j≠p.plain x m j ↔ j=p.site) ∧
        Quiet (p.plain x m) ∧ Alarm (p.flip x m) p.date := by
  obtain ⟨e,h⟩ := installation
  have a : Live (e.row (word 0)) := h _
  exact ⟨e,h,fun m p => ⟨a.one m p,a.plain m p,a.alarm m p⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
