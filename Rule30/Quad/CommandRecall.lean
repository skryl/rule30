import Rule30.Quad.CommandLagTrace
import Rule30.Quad.Remote

/-!
An earlier data bit becomes a physical result. After one complete
reset of the flag it has a dedicated site, 537. The ultimate result
can be evaluated for both initial inputs and both independent
substitutions at the result and at this site.
-/
namespace Rule30.Quad.Command.Recall
open Compact (Suffix)
open Fresh (assign)
open Remote (fill)

def P : Program := ⟨.imply,.set::List.replicate 13 .imply⟩
def R := P.rotate.rotate
def word (d : Bool) := 96162753576803048+d.toNat
def init (d : Bool) := seed P true (word d)
def raw (d : Bool) := run (init d) 8
def issued (d s : Bool) := assign (raw d) 1 s
def stored (d s : Bool) := run (issued d s) 536
def chosen (d s b : Bool) := assign (stored d s) 537 b

def outgoing (d s : Bool) := fill (sampleWord .imply (payload true (word d))) 0 s
def saved (d s : Bool) := fast .set (returned (outgoing d s))
def load (d s b : Bool) := fill (saved d s) 536 b

variable {x : Row} {p d s b : Bool} {v : Motion.Tape} {j : Int}

theorem keep (h : Input x v p) (lo : 7≤j) (b : Bool) :
    Input (assign x j b) v p := by
  apply make
  · intro i
    rw [assign,if_neg (by omega)]
    exact h.left i
  · rw [assign,if_neg (by omega),h.data]
  intro i a z
  rw [assign,if_neg (by omega),show i=1+↑(i-1).toNat by omega,
    h.digits (by omega),if_neg (by omega)]

theorem launch (d : Bool) :
    init d 7=d ∧ raw d 1=d ∧ Read (raw d) P.rotate.wire ∧
    Suffix (raw d) 1 (sampleWord .imply (payload true (word d))) := by
  have a : init d 7=d := by cases d <;> decide +kernel
  have h : Input (init d) P.wire true := prepared _ _ _
  rw [P.begin] at h
  have z := h.run8.2
  rw [a] at z
  exact ⟨a,z,h.run8.1,h.packed (suffix _ _ _)⟩

theorem transmit (d s : Bool) :
    Input (run (issued d s) 264) P.rotate.wire s ∧
    Suffix (run (issued d s) 264) 1 (returned (outgoing d s)) := by
  obtain ⟨_,_,h,w⟩ := launch d
  have m : Read (issued d s) P.rotate.wire := h.replace s
  exact ⟨h.sent s,m.word (Remote.suffix w 0 s)⟩

theorem reset (d s : Bool) :
    run (issued d s) 272 1=true ∧ Input (stored d s) R.wire true ∧
    Suffix (stored d s) 1 (saved d s) := by
  obtain ⟨h,w⟩ := transmit d s
  rw [P.rotate.begin] at h
  have z := h.run8.2
  have m := h.round
  have a := h.fast w
  rw [←run_add] at z m a
  exact ⟨z,m,a⟩

set_option maxRecDepth 10000 in
private theorem record : ∀ d s, (saved d s).testBit 536=(!s) := by decide +kernel

theorem wrote (d s : Bool) : stored d s 537=(!s) :=
  ((reset d s).2.2 536).symm.trans (record d s)

theorem rightmost (d : Bool) : Rightmost (stored d false) (stored d true) 537 := by
  have z : Rightmost (issued d false) (issued d true) 1 := by
    constructor
    · simp [issued,assign]
    intro i hi
    simp [issued,assign,show i≠1 by omega]
  exact z.after 536

theorem loaded (d s b : Bool) :
    Input (chosen d s b) R.wire true ∧ Suffix (chosen d s b) 1 (load d s b) := by
  have z := (reset d s).2
  exact ⟨keep z.1 (by decide) b,Remote.suffix z.2 536 b⟩

theorem origin (d : Bool) : issued d d=raw d := by
  funext i
  rw [issued,assign]
  split
  · subst i;exact (launch d).2.1.symm
  rfl

theorem ordinary (d : Bool) : stored d d=run (init d) 544 := by
  rw [stored,origin,raw,←run_add]

theorem retained (d s : Bool) : chosen d s (!s)=stored d s := by
  funext i
  rw [chosen,assign]
  split
  · subst i;exact (wrote d s).symm
  rfl

end Rule30.Quad.Command.Recall
