import Rule30.Quad.CommandArchive

/-!
Four increasing record addresses on a single 290-instruction cycle.
The program begins with the same two loads as the shorter Pair program.
-/
namespace Rule30.Quad.Command.Relay
open Stream

def l0 : Link := ⟨4,
  List.replicate 22 .keep ++ [.invert,.keep,.invert,.invert,.invert,.keep,.keep,.keep],
  [.invert,.invert,.invert,.invert,.invert,.keep,.keep,.keep,.keep,.invert,
    .keep,.keep,.keep,.keep,.keep],true⟩

def l1 : Link := ⟨6,
  List.replicate 31 .keep ++ [.invert,.keep,.invert,.invert,.keep,.invert,
    .invert,.invert,.keep,.keep,.keep],
  [.invert,.keep,.invert,.invert,.invert,.keep,.invert,.keep,.keep,.invert,
    .invert,.invert,.keep,.keep],true⟩

def l2 : Link := ⟨7,
  List.replicate 34 .keep ++ [.invert,.keep,.invert,.invert,.keep,.invert,.keep],
  [.keep,.keep,.keep,.invert,.keep,.invert,.invert,.keep,.keep,.keep,
    .invert,.keep,.keep,.keep,.invert,.invert,.keep,.keep,.keep,.keep,.keep],false⟩

def l3 : Link := ⟨9,
  List.replicate 45 .keep ++ [.invert,.keep,.invert,.invert,.invert,
    .keep,.invert,.keep,.invert],
  [.invert,.invert,.keep,.keep,.invert,.invert,.keep,.keep,.keep,.keep],false⟩

def prelude : List Op := [.imply,.set,.imply,.set] ++ List.replicate 18 .imply
def finish : List Op := [.imply,.erase,.set]
def third := l3.script++finish
def second := l2.script++third
def next := l1.script++second
def links := l0.script++next
def P : Program := ⟨.imply,[.set,.imply,.set] ++ List.replicate 18 .imply ++ links⟩
def initial (p q : Bool) := seed P true (Pair.word p q)

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem sound : l0.sound ∧ l1.sound ∧ l2.sound ∧ l3.sound := by decide +kernel
theorem schedule : P.ops=prelude++links := rfl
theorem count : P.ops.length=290 := by decide +kernel

def a0 (p q : Bool) := advance (Pair.entry p q) prelude
def a1 (p q : Bool) := advance (a0 p q) l0.script
def a2 (p q : Bool) := advance (a1 p q) l1.script
def a3 (p q : Bool) := advance (a2 p q) l2.script

def changed1 := advance (l0.register (a0 true true) false true) l0.get
def changed2 := advance changed1 l1.script
def changed3 := advance changed2 l2.script

end Rule30.Quad.Command.Relay
