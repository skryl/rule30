import Rule30.FlareMountProxy

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

/-- No high symbol is popped at a phase with a nonaligned rule. -/
def Safe {p : Program} (s : Config p) :=
  ∀ v,s.tape=true::v → (p.rules s.phase).length%p.size=0

def Clean (p : Program) (w : Word) := ∀ i, Safe (tapeAt p w i)
def liftState {p : Program} (s : Config p) : Config (proxy p) :=
  ⟨s.phase,s.tape⟩

variable {p : Program} {s : Config p} {w : Word} {j : Nat}

theorem unchanged (g : Safe s) : liftState (next s)=next (liftState s) := by
  cases s with
  | mk i v =>
    cases v with
    | nil => rfl
    | cons b v =>
      cases b
      · rfl
      have u : (p.rules i).length%p.size=0 := g v rfl
      simp [liftState,next,proxy,u]

theorem secure (e : Halts next halted (liftState s)) : Safe s := by
  intro v h
  apply Classical.byContradiction
  intro bad
  let q := proxy p
  let a := s.phase.val
  let r := a+(true::v).length
  have eq : phase q a=s.phase := Fin.ext (Nat.mod_eq_of_lt s.phase.isLt)
  have z : sees q a (lasting q r) (true::v)=true := by
    rw [sees,eq]
    have f : lasting q r s.phase=true := reserved r bad q.size
    rw [f];rfl
  obtain ⟨i,b⟩ := e
  have m : liftState s=start q a (true::v) := by rw [liftState,start,eq,h]
  rw [m] at b
  exact survives (alignedProxy p) (e:=r) rfl z i b

theorem nextHalt {c : Config p} (h : Halts next halted c) : Halts next halted (next c) := by
  obtain ⟨n,b⟩ := h
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    change c.tape=[] at b
    change (next c).tape=[]
    rw [next,b]
    exact b
  | succ n => exact ⟨n,b⟩

theorem agrees (z : persistent (proxy p) w=false) (j : Nat) :
    liftState (tapeAt p w j)=tapeAt (proxy p) w j ∧
    Halts next halted (liftState (tapeAt p w j)) := by
  induction j with
  | zero => exact ⟨rfl,(classification (alignedProxy p) w).mpr z⟩
  | succ j ih =>
    unfold tapeAt at *
    rw [Focus.Path.successor,Focus.Path.successor,unchanged (secure ih.2)]
    exact ⟨congrArg next ih.1,nextHalt ih.2⟩

theorem cleanAgrees (g : Clean p w) (j : Nat) :
    liftState (tapeAt p w j)=tapeAt (proxy p) w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold tapeAt at *
    rw [Focus.Path.successor,Focus.Path.successor,unchanged (g j),ih]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
