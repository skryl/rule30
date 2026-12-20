import Rule30.BobbinLogicReturnCallsAgesCycle

/-! At each of the first 87 cuts of the true branch the middle word
must remain present, with final residue in {0,1,3}. The input phase
history on the left need not be known to use this exclusion. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Tail
set_option Elab.async false
set_option maxRecDepth 12000

def Allowed (w : Tape) := w≠[] ∧ Clean w

theorem present {u v t s : Tape} (g : Sends s u t v) (e : v≠[]) : u≠[] := by
  intro h
  subst u
  exact e (g.2.symm.trans (Sends.empty s).2)

theorem test {e : Bool} {w : Bool → Word} {c : Block} {f : Bool → Program} {u : Program}
    (g : Valid e w c f u) : c.test.middle≠[] := by
  intro x
  have h := (g.1 true).1.1
  rw [x,Action.none] at h
  exact (show (0 : Digit)≠1 by decide) (List.cons.inj h).1

theorem pre {s u v : Tape} {n : Nat} (g : Sends s u (idle n) v)
    (e : Allowed v) : Allowed u :=
  ⟨present g e.1,fun h => e.2.1 (edge (Tail.fixed n) g h),fun h => e.2.2 (idleFour n g h)⟩

theorem before {s u v : Tape} {n q : Nat} {w : Word} (a : w.length%2=0)
    (g : Sends s u (idle n ++ window q w.length) (v ++ Reel.ticks 2 (value w)))
    (e : Allowed v) : Allowed u := by
  refine ⟨present g (by simp [e.1]),?_,?_⟩
  · intro h
    have z := ((Tail.fixed n).thenRun
      ((scaled w.length).thenRun (Reel.copies (Tail.fixed (75+37*q-37*w.length)) (5^w.length))))
    have r := edge z g h
    have l := bound w
    obtain ⟨k,y⟩ := Nat.exists_eq_add_of_le (show 1+value w≤5^w.length by omega)
    rw [show 5^w.length=k+1+value w by omega,Reel.ticks_add] at r
    have t := r.cancel
    rw [Reel.ticks,Action.rep.back] at t
    exact e.2.1 (t.trans ⟨_,rfl⟩)
  intro h
  have z := (idleFour n).thenRun ((twiceFour w.length a).thenRun (idleFour (75+37*q-37*w.length)))
  have r := z g h
  cases k : value w with
  | zero =>
    rw [k,show Reel.ticks 2 0=[] from rfl,List.append_nil] at r
    exact e.2.2 r
  | succ m =>
    rw [k,Reel.ticks,Action.rep.back,←List.append_assoc] at r
    obtain ⟨_,y⟩ := r
    have f := congrArg List.getLast? y
    simp at f

theorem part {s u v z : Tape} {n : Nat} (h : Sends s u (idle n ++ z) v)
    (k : Nat) (l : k≤n) :
    Sends (s.drop k) (Action.below u (s.take k)) (idle (n-k)++z) v := by
  have f := h.1
  rw [←List.take_append_drop k s,Action.extend] at f
  have m : k≤s.length := by
    have y := congrArg List.length h.1
    rw [Action.length,List.length_append,idle,List.length_replicate] at y
    omega
  have j : (Action.act u (s.take k)).length=k := by simp [Action.length, Nat.min_eq_left m]
  have a := congrArg (List.drop k) f
  have remove (x y : Tape) (m : x.length=k) : (x++y).drop k=y := by
    rw [←m,List.drop_left]
  rw [remove _ _ j,List.drop_append_of_le_length (show k≤(idle n).length by
    rw [idle,List.length_replicate]; exact l),idle,List.drop_replicate] at a
  exact ⟨a,by rw [←Action.below.append,List.take_append_drop,h.2]⟩

variable {e : Bool} {w : Bool → Word} {c : Block} {f : Bool → Program} {u : Program}

def prefixPhases (w : Bool → Word) :=
  output true 0 ++ output true (Tail.cost (pushed w))

def middle (c : Block) (w : Bool → Word) (k : Nat) :=
  Action.below c.test.middle ((prefixPhases w).take k)

theorem safe (g : Valid e w c f u) (a : Allowed (f true).middle) (k : Nat) (l : k≤87) :
    Allowed (middle c w k) := by
  have b := (g.1 true).1.thenRun (g.2 true).1
  have r : Sends (prefixPhases w) c.test.middle
      (idle 87 ++ window (Tail.cost (pushed w)) (carry w true).length)
      ((f true).middle ++ Reel.ticks 2 (value (carry w true))) := by
    rw [carry,List.length_reverse]
    exact b
  exact before (w:=carry w true) (by rw [size];omega) (part r k l) a

theorem echoCuts {v : Program} (g : Echoes c v) (k : Nat) (l : k≤87) :
    Allowed (middle c echo k) :=
  safe g ⟨test g,(echoes g).1⟩ k l

theorem activeCuts {p : CTS.Program} {j : Fin p.size} {d : Tail.Plan p}
    (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) (k : Nat) (l : k≤87) :
    Allowed (middle (d.active i e) (rule (p.rules i)) k) :=
  safe ((h i).2 e)
    ⟨test ((h (Tail.advance p i)).2 _),(active h ne (Tail.advance p i) _).1⟩ k l

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
