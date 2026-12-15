import Rule30.DoubleTapePentTable
import Rule30.Simulation

/-!
A four-phase cyclic tag system with all two-symbol initial words.
Four fixed maps on five labels implement its closed set of residual words.
Label 3 stands for the absorbing empty word in every phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
set_option Elab.async false

def append (i : Fin 4) : List Bool :=
  [[false],[true],[false,false,true],[]][i.val]!

def program : CTS.Program := ⟨4,by decide,append⟩

def word (i : Fin 4) (q : State) : List Bool :=
  let words : List (List (List Bool)) :=
    [ [[false,true],[false,false],[true,false],[],[true,true]],
      [[true],[false],[false,false],[],[true,false]],
      [[false],[false],[false,true],[],[true]],
      [[true],[true],[true],[],[false,false,true]] ]
  words[i.val]![q.val]!

def action (i : Fin 4) (q : State) : State :=
  let maps : List (List State) :=
    [[0,1,2,3,4],[4,3,0,3,2],[3,3,0,3,4],[3,3,3,3,0]]
  maps[i.val]![q.val]!

def phase (n : Nat) : Fin 4 := ⟨n%4,by omega⟩

def following (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,by omega⟩

def start (a b : Bool) : State :=
  if a then if b then 4 else 2 else if b then 0 else 1

def labelAt (q : State) : Nat → State
  | 0 => q
  | n+1 => action (phase n) (labelAt q n)

def source (q : State) (n : Nat) :=
  iterateSource CTS.next (CTS.initial program (word 0 q)) n

theorem initial (a b : Bool) : word 0 (start a b)=[a,b] := by cases a <;> cases b <;> rfl

theorem empty (i : Fin 4) (q : State) : word i q=[] ↔ q=3 := by decide +revert +kernel

def residual (i : Fin 4) (w : List Bool) : List Bool :=
  match w with
  | [] => []
  | b::v => if b then v ++ append i else v

theorem pop (i : Fin 4) (q : State) :
    word (following i) (action i q)=residual i (word i q) := by decide +revert +kernel

theorem nextPhase (n : Nat) : phase (n+1)=following (phase n) := by
  apply Fin.ext
  unfold following phase
  dsimp
  omega

theorem nextSource (q : State) (n : Nat) : source q (n+1)=CTS.next (source q n) := by
  have succ (c : CTS.Config program) (j : Nat) :
      iterateSource CTS.next c (j+1)=CTS.next (iterateSource CTS.next c j) := by
    induction j generalizing c with
    | zero => rfl
    | succ j ih => exact ih (CTS.next c)
  exact succ _ _

/-- The logical tape is recovered at every step, including after early exhaustion.
    The phase freezes when the source halts. -/
theorem faithful (q : State) (n : Nat) :
    (source q n).tape=word (phase n) (labelAt q n) ∧
    ((source q n).tape≠[] → (source q n).phase=phase n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [nextSource,labelAt,nextPhase,pop,←ih.1]
    cases e : (source q n).tape with
    | nil =>
      rw [CTS.next,e]
      exact ⟨e,fun h => False.elim (h e)⟩
    | cons b v =>
      have r := ih.2 (by simp [e])
      rw [CTS.next,e,←r]
      exact ⟨rfl,fun _ => rfl⟩

theorem stopped (q : State) (n : Nat) : CTS.halted (source q n) ↔ labelAt q n=3 := by
  rw [CTS.halted,(faithful q n).1,empty]

def collapse (q : State) : State := if q=0 then 0 else 3

theorem cycle (q : State) (k : Nat) :
    labelAt q (4*(k+1))=collapse (labelAt q (4*k)) := by
  have f (r : State) : action 3 (action 2 (action 1 (action 0 r)))=collapse r :=
    by decide +revert +kernel
  rw [Nat.mul_succ,labelAt,labelAt,labelAt,labelAt,
      show phase (4*k+3)=3 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k+2)=2 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k+1)=1 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k)=0 by apply Fin.ext;dsimp [phase];omega,f]

theorem closed (q : State) (k : Nat) : labelAt q (4*(k+1))=collapse q := by
  induction k with
  | zero => exact cycle q 0
  | succ k ih =>
    rw [cycle,ih]
    exact (show ∀ r : State, collapse (collapse r)=collapse r by decide) q

theorem live (k : Nat) : labelAt 0 (4*k)=0 := by
  cases k with
  | zero => rfl
  | succ k => exact closed 0 k

theorem generated (k : Nat) :
    (source 0 (4*k+1)).tape=[true] ∧
    (source 0 (4*k+2)).tape=program.rules ⟨1,by decide⟩ ∧
    (source 0 (4*k+3)).tape=program.rules ⟨2,by decide⟩ ∧
    (source 0 (4*k+4)).tape=[false,true] := by
  rw [(faithful ..).1,(faithful ..).1,(faithful ..).1,(faithful ..).1,
      show 4*k+4=4*(k+1) by omega,live,
      show phase (4*(k+1))=0 by apply Fin.ext;dsimp [phase];omega,
      labelAt,labelAt,labelAt,labelAt,labelAt,labelAt,live,
      show phase (4*k+3)=3 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k+2)=2 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k+1)=1 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k)=0 by apply Fin.ext;dsimp [phase];omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem never (n : Nat) : ¬CTS.halted (source 0 n) := by
  let k := n/4
  obtain ⟨a,b,c,_⟩ := generated k
  rcases (show n=4*k ∨ n=4*k+1 ∨ n=4*k+2 ∨ n=4*k+3 by unfold k;omega) with h|h|h|h
  · rw [h,stopped,live];decide
  · rw [h,CTS.halted,a];decide
  · rw [h,CTS.halted,b];decide
  rw [h,CTS.halted,c];decide

theorem halts (q : State) :
    Halts CTS.next CTS.halted (CTS.initial program (word 0 q)) ↔ q≠0 := by
  constructor
  · rintro ⟨n,h⟩ rfl
    exact never n h
  intro h
  exact ⟨4,(stopped q 4).mpr ((closed q 0).trans (if_neg h))⟩

theorem language (a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program [a,b]) ↔ a=true ∨ b=false := by
  rw [←initial a b,halts]
  cases a <;> cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
