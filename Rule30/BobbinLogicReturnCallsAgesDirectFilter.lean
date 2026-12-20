import Rule30.BobbinLogicReturnCallsAgesDirectSeed

/-! Independent of the program and of the size of any appendant,
the first 72 phases on the zero and end branches are fixed. Every
possible seed must map both input prefixes to their specified outputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Action (act)
open Tail (Program rule idle)
set_option Elab.async false
set_option maxRecDepth 12000

def fixedIn (m : Tail.Direct.Mode) := Tail.Triple.path m ++ idle 59
def fixedOut (m : Tail.Direct.Mode) := (Tail.Direct.top m).tail

def pass (z : Tape) :=
  act z (fixedIn (some false)).tail=(fixedOut (some false)).tail ∧
  act (Normal.move 4 z) (fixedIn none).tail=(fixedOut none).tail

instance (z : Tape) : Decidable (pass z) := by unfold pass;infer_instance

theorem leading {s t x y a : Tape} (h : act a (s++x)=t++y) (l : s.length=t.length) :
    act a s=t := by
  rw [Action.extend] at h
  have r := congrArg (List.take t.length) h
  rw [List.take_left,←l,←Action.length a s,List.take_left] at r
  exact r

theorem anchored {s a v : Tape} {q n : Nat} {m : Tail.Direct.Mode}
    (h : SendsTo (Tail.Direct.passive m q n) a (Tail.Direct.exit m q) v)
    (e : Tail.Direct.passive m q n=fixedIn m++s) : act a (fixedIn m)=fixedOut m := by
  have z := h.1
  rw [e,Tail.Direct.exit,List.append_assoc,List.append_assoc] at z
  apply leading z
  cases m with
  | none => rfl
  | some b => cases b <;> rfl

theorem zero (q : Nat) : Tail.Direct.passive (some false) q 0 =
    fixedIn (some false)++idle (9+q) := by
  simp only [Tail.Direct.passive,Tail.Direct.window,fixedIn,Tail.shifts,List.nil_append,
    Nat.mul_zero,Nat.sub_zero,List.append_assoc,idle,List.replicate_append_replicate]
  rw [show 59+(9+q)=68+q by omega]

theorem endCase (q n : Nat) : Tail.Direct.passive none q n =
    fixedIn none++(idle (1+q)++suffix) := by
  simp only [Tail.Direct.passive,Tail.Direct.window,fixedIn,List.append_assoc,idle]
  rw [←List.append_assoc (List.replicate 59 1),List.replicate_append_replicate,
    show 59+(1+q)=60+q by omega]

variable {p : CTS.Program} {d : Tail.Direct.Plan p} {j : Fin p.size}

theorem required (h : Closed d) (j : Fin p.size) : pass (seed d j) := by
  have g := (h j).2 true
  let u := (d.active j true).last
  have m : act u (0::(fixedIn (some false)).tail)=3::(fixedOut (some false)).tail :=
    anchored (g (some false)).2 (zero _)
  have n : act u (4::(fixedIn none).tail)=2::(fixedOut none).tail :=
    anchored (g none).2 (endCase _ _)
  have b : (send 4 u).ones=Normal.move 4 (seed d j) := Normal.uniform u 4
  rw [Action.act,b] at n
  exact ⟨(List.cons.inj m).2,(List.cons.inj n).2⟩

def filtered (p : CTS.Program) (j : Fin p.size) (z : Tape) :=
  if pass z then candidate p j z else false

theorem filterSearch (ne : p.rules j≠[]) :
    (∃d : Tail.Direct.Plan p,Closed d) ↔ ∃z,filtered p j z=true := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨seed d j,by rw [filtered,if_pos (required h j),complete h ne]⟩
  rintro ⟨z,a⟩
  rw [filtered] at a
  split at a
  · exact ⟨_,sound a⟩
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
