import Rule30.BobbinLogicReturnCallsAgesSeedFilter
import Rule30.BobbinLogicTailDirect

/-! Direct stack change recovers an unknown echo program from its
unseparated word. The end branch already excludes a trailing two,
so no cycle or growth argument is needed for this split. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Unframed
open Tail
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

variable {q : Nat} {n : Direct.Mode → Nat} {c t : Program} {f : Direct.Mode → Program}

theorem noTwo (g : Direct.Works q n c f) (e : (f none).middle=[]) :
    ¬Edge.Ends c.middle [2] := by
  intro a
  have h := Edge.edge (Direct.push none q (n none) 1) (g none).1 a
  have r := h.size
  rw [e,List.length_nil,Direct.spare] at r
  exact (show ¬(units 1).length ≤ 0 by decide) r

def join (c : Program) := c.middle++c.last
def sample (w : Tape) := (turns ⟨3,unitWord ++ w⟩ 81).ones

theorem trial (g : Direct.Echoes c t) :
    sample (join c)=c.middle++[2]++c.last := by
  have r := Direct.run g (some true) 0 0
  change turns ⟨3,unitWord++c.middle++[]++c.last⟩ 81=
    ⟨3,[]++(c.middle++[2])++[]++c.last⟩ at r
  rw [List.nil_append,List.append_nil,List.append_nil,List.append_assoc] at r
  rw [sample,join,r]

theorem split (g : Direct.Echoes c t) :
    Seed.agreed (join c) (sample (join c))=c.last := by
  have h := noTwo g rfl
  rw [trial g,join,Seed.agreed,List.reverse_append,
    List.reverse_append (as:=c.middle++[2]) (bs:=c.last),
    Seed.common.same,List.reverse_append (as:=c.middle) (bs:=[2])]
  change (c.last.reverse ++ Seed.common c.middle.reverse (2::_)).reverse=_
  rw [Seed.common.first h,List.append_nil,List.reverse_reverse]

def recover (w : Tape) : Program :=
  let z := Seed.agreed w (sample w)
  ⟨Seed.trim z.length w,z⟩

theorem recovered (g : Direct.Echoes c t) : recover (join c)=c := by
  rw [recover,split g,join,Seed.trim_append]

def active (b : Bool) := Direct.output (some b) 0
def passive (b : Bool) := Direct.passive (some b) 0 1

theorem loop (g : Direct.Echoes c t) (b : Bool) :
    Sends (active b) c.middle (passive b) (c.middle++Reel.ticks 2 (digit b)) :=
  (g (some b)).1

theorem erased (g : Direct.Echoes c t) :
    Sends (Direct.output none 0) c.middle (Direct.passive none 0 1) [] := (g none).1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Unframed
