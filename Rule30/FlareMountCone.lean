import Rule30.FlareMountPartial

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Prefix (alarm)

variable {p : Program} {i : Phase p} {w : Word}

/-- Every phase can be reached with any tail by prepending i zeros. -/
def Traps (p : Program) :=
  ∀ i : Phase p, (p.rules i).length%p.size≠0 →
    ∀ v, ¬Halts next halted (Config.mk i (true::v))

theorem prefixZeros (p : Program) (a n : Nat) (v : Word) :
    iterateSource next (start p a (List.replicate n false++v)) n=start p (a+n) v := by
  induction n generalizing a with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,iterateSource,pop,if_neg (by decide),
      List.append_nil,ih,show a+1+n=a+(n+1) by omega]

theorem exposed (p : Program) (i : Phase p) (v : Word) :
    tapeAt p (List.replicate i.val false++v) i.val=Config.mk i v := by
  rw [tapeAt,Focus.Path.state,←zero,prefixZeros,Nat.zero_add]
  exact congrArg (fun s => Config.mk s v) (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem captures (c : Complete p (proxy p)) : Traps p := by
  intro i u v h
  let w := List.replicate i.val false++true::v
  have l : Halts next halted (initial p w) := by
    obtain ⟨t,b⟩ := h
    refine ⟨i.val+t,?_⟩
    rw [compose,show iterateSource next (initial p w) i.val=Config.mk i (true::v)
      from exposed p i (true::v)]
    exact b
  have y := ((verdict p w).mp (c w l)).2 i.val
  unfold w at y
  rw [exposed] at y
  exact u (y v rfl)

theorem trapped (g : Traps p) : Complete p (proxy p) := by
  intro w h
  apply (verdict p w).mpr
  refine ⟨h,?_⟩
  have later (j : Nat) : Halts next halted (tapeAt p w j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [tapeAt,Focus.Path.successor]
      exact nextHalt ih
  intro j v e
  apply Classical.byContradiction
  intro k
  apply g (tapeAt p w j).phase k v
  rw [←e]
  exact later j

theorem coverage (p : Program) : Complete p (proxy p) ↔ Traps p :=
  ⟨captures,trapped⟩

def full (g : Traps p) : CTS.Certificate p :=
  certificate (proxySound p) (trapped g)

theorem fullCorrect (g : Traps p) (w : Word) :
    Halts next halted (initial p w) ↔ alarm.eventually ((patched p).row w) :=
  (full g).correct w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
