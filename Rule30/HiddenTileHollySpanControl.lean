import Rule30.HiddenTileHollySpanCode

/-! A three-turn write followed by reversible crossings. Each older
bit is used at two contacts, three turns apart, without loss of
any of the three pending appends. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)

def boot (a b c : Bool) := triple a b (!c)
def digit (ds : Word) (j : Nat) := ds[j]?.getD false
def mask (ds : Word) (k : Nat) :=
  if k%3=2 then true else if k%3=0 ∧ 3≤k then digit ds ((k-3)/6) else false
def mixIn (d : Bool) : Op := fun i => Hub.first i ^^ d
def control (ds : Word) : Program := fun k =>
  if k<drain ds then mixIn (mask ds k) else op (phase (k-drain ds))
def reg (a b c : Bool) (ds : Word) := state (maps (control ds)) 0 (boot a b c)
def Loaded (x : Row) (a b c : Bool) (ds : Word) :=
  Ready x (control ds) 0 (boot a b c)

variable {a b c : Bool} {ds : Word} {j k : Nat}

theorem cyclic (ds : Word) : Repeats (control ds) (drain ds) 6 := by
  refine ⟨by decide,fun k l => ?_⟩
  have e : phase (k+6-drain ds)=phase (k-drain ds) := by apply Fin.ext;unfold phase;dsimp;omega
  rw [control,control,if_neg (by omega),if_neg (by omega),e]

theorem step (a b c : Bool) (ds : Word) (k : Nat) :
    reg a b c ds (k+1)=next (control ds k) (reg a b c ds k) := by
  rw [reg,state,maps,Nat.zero_add]

theorem turn (a b c d : Bool) :
    next (mixIn d) (triple a b c)=triple b c (a ^^ d) := by decide +revert +kernel

theorem first (ds : Word) : control ds 0=mixIn false ∧ control ds 1=mixIn false ∧
    control ds 2=mixIn true := by
  have l : 2<drain ds := by unfold drain date;omega
  unfold control mask
  simp [show 0<drain ds by omega,show 1<drain ds by omega,l]

theorem start (a b c : Bool) (ds : Word) :
    reg a b c ds 1=triple b (!c) a ∧ reg a b c ds 2=triple (!c) a b ∧
    reg a b c ds 3=triple a b c := by
  have z : reg a b c ds 0=triple a b (!c) := rfl
  rw [step a b c ds 2,step a b c ds 1,step a b c ds 0,z,
    (first ds).1,(first ds).2.1,(first ds).2.2,turn,turn,turn]
  simp

theorem settings (l : j<ds.length) :
    control ds (date j)=mixIn (digit ds j) ∧ control ds (date j+1)=mixIn false ∧
    control ds (date j+2)=mixIn true ∧ control ds (date j+3)=mixIn (digit ds j) ∧
    control ds (date j+4)=mixIn false ∧ control ds (date j+5)=mixIn true := by
  unfold control mask drain date
  repeat' first | apply And.intro | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  all_goals first | rfl | (apply congrArg mixIn;apply congrArg (digit ds);omega)

theorem saved (a b c : Bool) (ds : Word) (j : Nat) (l : j≤ds.length) :
    reg a b c ds (date j)=triple a b c := by
  induction j with
  | zero => exact (start a b c ds).2.2
  | succ j ih =>
    obtain ⟨r,s,u,v,w,z⟩ := settings (show j<ds.length by omega)
    rw [show date (j+1)=date j+6 by unfold date;omega,
      step,step,step,step,step,step,ih (by omega),r,s,u,v,w,z,
      turn,turn,turn,turn,turn,turn]
    generalize digit ds j=d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem after (a b c : Bool) (ds : Word) (k : Nat) :
    reg a b c ds (drain ds+k)=tail (triple a b c) k := by
  induction k with
  | zero => exact saved a b c ds _ (Nat.le_refl _)
  | succ k ih =>
    rw [show drain ds+(k+1)=drain ds+k+1 by omega,step,control,if_neg (by omega),
      Nat.add_sub_cancel_left,ih,tail]

end Rule30.HiddenTile.Holly.Home.Toggle.Span
