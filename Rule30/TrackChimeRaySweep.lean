import Rule30.TrackChimeRayClock

/-! The scanner waits on one vertical until a heartbeat discrepancy.
It then takes one step east on every tick. Its local control needs only
two residues modulo 143 and a mode. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false
set_option maxHeartbeats 1400000

def phase (j : Int) : Fin 143 := ⟨(j%143).toNat,by omega⟩

structure Cursor where
  site : Int
  carry : Fin 143
  listening : Option (Fin 143)

def arm (z : Cursor) : Cursor := ⟨z.site,z.carry,some z.carry⟩
def go (z : Cursor) : Cursor := ⟨z.site+1,z.carry,none⟩
def step (z : Cursor) (b : Bool) : Cursor :=
  match z.listening with
  | none => go z
  | some k =>
    if b=Flare.bit k.val then ⟨z.site,phase (↑z.carry.val-1),some (phase (↑k.val+39))⟩
    else go z

def sweep (x : Row) (t : Nat) (z : Cursor) : Nat → Cursor
  | 0 => z
  | n+1 =>
    let a := sweep x t z n
    step a (run x (t+n) a.site)

theorem speed (z : Cursor) (b : Bool) :
    (step z b).site=z.site ∨ (step z b).site=z.site+1 := by
  unfold step
  split
  · exact .inr rfl
  split
  · exact .inl rfl
  exact .inr rfl

def east (t : Nat) (j : Int) : Cursor := ⟨j+↑t,phase (18+j),none⟩

def listen (t : Nat) (j : Int) (s : Nat) : Cursor :=
  ⟨j+↑t,phase (18+j-↑s),some (phase (18+j+39*↑s))⟩

theorem tune (j : Int) : Flare.bit (phase j).val=Flare.bit j := by
  apply Flare.same
  dsimp only [phase]
  omega

theorem idle (j : Int) (t s : Nat) :
    step (listen t j s) (Flare.bit (18+j+39*↑s))=listen t j (s+1) := by
  simp only [listen,step,tune,if_true]
  congr 1
  · apply Fin.ext;unfold phase;dsimp only;omega
  · congr 1
    apply Fin.ext;unfold phase;dsimp only;omega

theorem fire (j y : Int) (t s : Nat) (e : y+↑s=j) :
    step (listen t j s) (!Flare.bit (18+j+39*↑s))=east (t+(s+1)) y := by
  simp only [listen,step,tune]
  rw [if_neg (by simp)]
  unfold go east
  dsimp only
  congr 1
  · omega
  rw [show 18+j-↑s=18+y by omega]

theorem cruise (t u : Nat) (y : Int) (b : Bool) :
    step (east (t+u) y) b=east (t+(u+1)) y := by
  unfold east
  simp only [step,go]
  congr 1
  omega

variable {p : CTS.Program} {w : Word} {t s u : Nat} {y j : Int}

theorem prefixed (h : Pulse.Signal (Cone.row p w) t y true) (l : j<0)
    (e : y+↑u=j) (v : s≤u) :
    sweep (Cone.row p w) t (arm (east t j)) s=listen t j s := by
  induction s with
  | zero => simp [sweep,listen,east,arm]
  | succ s ih =>
    have f := Pulse.before h (show s<u by omega)
    rw [Pulse.column,show y+↑t+↑u=j+↑t by omega,e,Cone.row,Short.west _ _ _ l] at f
    rw [sweep,ih (by omega)]
    exact (congrArg (step (listen t j s)) f).trans (idle j t s)

theorem acquired (h : Pulse.Signal (Cone.row p w) t y true) (l : j<0)
    (e : y+↑u=j) (v : u<s) :
    sweep (Cone.row p w) t (arm (east t j)) s=east (t+s) y := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z : s=u
    · subst s
      have f := Pulse.edge h u
      rw [Pulse.column,show y+↑t+↑u=j+↑t by omega,e,Cone.row,Short.west _ _ _ l,
        Bool.xor_true] at f
      rw [sweep,prefixed h l e (by omega)]
      exact (congrArg (step (listen t j u)) f).trans (fire j y t u e)
    rw [sweep,ih (by omega)]
    exact cruise t s y _

end Rule30.TrackChime.Ray
