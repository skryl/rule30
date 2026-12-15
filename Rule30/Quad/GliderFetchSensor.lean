import Rule30.Quad.GliderFetchOrbit

/-! A fixed finite receiver for the two ordinary columns. Its state
space has 8192 possible shift registers, 4934 delay states and two
absorbing answer states. No tick or position enters the transition. -/
namespace Rule30.Quad.Glider.Fetch.Sensor
open Threshold (signal First seen)
open Branch (Block)
open Lamp.Block (total)

abbrev Window := Fin 13 → Bool

inductive Mode where
  | watch (w : Window)
  | wait (d : Fin 4934)
  | done (v : Bool)

def push (w : Window) (b : Bool) : Window := fun i =>
  if h : i.val<12 then w ⟨i.val+1,by omega⟩ else b

def word (w : Window) := ∀ i : Fin 13,w i=(2292:Nat).testBit i.val
instance (w : Window) : Decidable (word w) := by unfold word;infer_instance

def next (m : Mode) (strobe data : Bool) :=
  match m with
  | .watch w => if word (push w strobe) then Mode.wait 4933 else .watch (push w strobe)
  | .wait d => if d.val=0 then Mode.done data else Mode.wait ⟨d.val-1,by omega⟩
  | .done b => Mode.done b

def poll (x : Row) : Nat → Mode
  | 0 => .watch (fun _ => true)
  | n+1 => next (poll x n) (run x n (-54)) (run x n (-1561))

def history (x : Row) (n : Nat) : Window := fun i =>
  if n+i.val<13 then true else run x (n+i.val-13) (-54)

variable {x : Row} {s t n : Nat}

theorem append (x : Row) (n : Nat) :
    push (history x n) (run x n (-54))=history x (n+1) := by
  funext i
  unfold push history
  split
  · dsimp only
    rw [show n+(i.val+1)=n+1+i.val by omega]
  rw [if_neg (by omega),show n+1+i.val-13=n by omega]

theorem full (n : Nat) : word (history x n) ↔ 13≤n ∧ signal x (n-13) := by
  by_cases g : n<13
  · have v : ¬word (history x n) := by
      intro h
      have y := h ⟨0,by decide⟩
      simp only [history,Nat.add_zero,if_pos g] at y
      contradiction
    simp [v,show ¬13≤n by omega]
  rw [and_iff_right (by omega : 13≤n)]
  unfold signal word
  apply forall_congr'
  intro i
  rw [history,if_neg (by omega),show n+i.val-13=n-13+i.val by omega]

theorem watching (h : ∀ s,s+13≤n → ¬signal x s) : poll x n=.watch (history x n) := by
  induction n with
  | zero =>
    rw [poll]
    congr 1
    funext i
    rw [history,if_pos (by omega)]
  | succ n ih =>
    have v : ¬word (history x (n+1)) := by
      intro p
      obtain ⟨u,q⟩ := (full _).mp p
      exact h _ (by omega) q
    rw [poll,ih (fun s hs => h s (by omega)),next,append,if_neg v]

theorem armed (a : First x t) : poll x (t+13)=Mode.wait 4933 := by
  have g : word (history x (t+13)) :=
    (full _).mpr ⟨by omega,by rw [Nat.add_sub_cancel];exact a.1⟩
  rw [show t+13=t+12+1 by omega,poll,
    watching (fun s e => a.2 _ (by omega)),next,append,if_pos g]

theorem waiting (a : First x t) (n : Nat) (h : n≤4933) :
    poll x (t+13+n)=.wait ⟨4933-n,by omega⟩ := by
  induction n with
  | zero => exact armed a
  | succ n ih =>
    rw [Nat.add_succ,poll,ih (by omega),next]
    dsimp only
    rw [if_neg (by omega)]
    apply congrArg Mode.wait
    exact Fin.ext (by dsimp only;omega)

theorem stored (a : First x t) (n : Nat) (g : t+4947≤n) :
    poll x n=.done (run x (t+4946) (-1561)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le g
  clear g
  induction l with
  | zero =>
    rw [Nat.add_zero,show t+4947=t+4946+1 by omega,poll,
      show t+4946=t+13+4933 by omega,waiting a 4933 (by decide)]
    rfl
  | succ l ih => rw [Nat.add_succ,poll,ih,next]

def accepts (x : Row) := ∃ n,poll x n=.done true

theorem before (a : First x t) (g : n<t+4947) (v : Bool) : poll x n≠.done v := by
  by_cases early : n<t+13
  · rw [watching (fun s e => a.2 _ (by omega))]
    intro p;contradiction
  rw [show n=t+13+(n-(t+13)) by omega,waiting a _ (by omega)]
  intro p;contradiction

theorem accept (a : First x t) :
    accepts x ↔ run x (t+4946) (-1561)=true := by
  constructor
  · rintro ⟨n,h⟩
    have e : t+4947≤n := Nat.le_of_not_gt (fun l => before a l _ h)
    rw [stored a _ e] at h
    exact Mode.done.inj h
  exact fun h => ⟨t+4947,by rw [stored a _ (by omega),h]⟩

theorem receives (w : Block) (m : Memory) :
    accepts (input w m) ↔ total w≤0 ∧ (m (-total w).toNat).value=true := by
  by_cases e : total w≤0
  · obtain ⟨a,b⟩ := selected w m (-total w).toNat (by omega)
    rw [accept a,and_iff_right e]
    simpa using congrArg (fun b => b=true) b.answer
  constructor
  · rintro ⟨n,h⟩
    rw [watching (fun s _ z => late w m (by omega) ⟨s,z⟩)] at h
    contradiction
  exact fun h => False.elim (e h.1)

end Rule30.Quad.Glider.Fetch.Sensor
