import Rule30.CompassPilotRegister

/-!
A 70-state implementation. Once all nine possible completions
already force a mark, one accepting sink suffices. The tables
below are checked on all states, input bits and phase pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

abbrev Key := Fin 70
def field (w c : Nat) (i : Key) := (c >>> (w*i.val)) &&& (2^w-1)
def key (n : Nat) : Key := ⟨n%70,by omega⟩
def phase (n : Nat) : P := ⟨n%3,by omega⟩

def values : Nat := 0x11f4d7a47e35f23d30db47da3f9af6d7e8ed47a23d70da86ec5b51fad7d6bbc7663a71ea8f6c3721bf16f47fb5fdaf31db8eac7b21bd0d88b745a11f0d788ea475e3cb0d78b3c5a91ee47a8eb479e1b31698b623e48f91d88f343262d647b228c3220644508fbc32a06845200140cc002000
def zeroes : Nat := 0x1fbd8b1182e86ae12a51053404a8df3c40ecfba72e1bb66ad19b262bd69558509294e407a4443508c3c74e1b3464c172c18991083810b0e284880014181
def ones : Nat := 0x3a00e1c395241c387203c3870e35fbd0e1c3870e1c3870e1c3870ec17070e1d5aa501d325461c3a03e1c3870e1c3870e54a12203c68c0e1c3870e18202
def accepting : Nat := 0x3bfbfbf7dffffddae0

def table (i : Key) : Register :=
  let z := field 13 values i
  ⟨phase z,phase (z/3),fun q m => (z/9).testBit (3*q.val+m.val)⟩

def transition (i : Key) (b : Bool) :=
  key (field 7 (if b then ones else zeroes) i)

def flag (i : Key) := accepting.testBit i.val

def Same (x y : Register) :=
  (∀ q m, x.bad q m=y.bad q m) ∧
  ((x.phase=y.phase ∧ x.offset=y.offset) ∨ ∀ q m, x.bad q m=true)

instance (x y : Register) : Decidable (Same x y) := by
  unfold Same;infer_instance

theorem trans {x y z : Register} (g : Same x y) (h : Same y z) : Same x z := by
  refine ⟨fun q m => (g.1 q m).trans (h.1 q m),?_⟩
  rcases g.2 with ⟨u,v⟩|s
  · rcases h.2 with ⟨r,t⟩|f
    · exact .inl ⟨u.trans r,v.trans t⟩
    exact .inr (fun q m => (g.1 q m).trans (f q m))
  exact .inr s

theorem forward {x y : Register} (g : Same x y) (b : Bool) :
    Same (update x b) (update y b) := by
  rcases g.2 with ⟨u,v⟩|s
  · exact ⟨fun q m => by simp only [update,u,v,g.1],.inl (by simp [update,u,v])⟩
  have h (q m : P) : y.bad q m=true := (g.1 q m).symm.trans (s q m)
  exact ⟨fun q m => by simp [update,s,h],.inr (fun q m => by simp [update,s])⟩

theorem sameAnswer {x y : Register} (g : Same x y) : answer x=answer y := by
  rcases g.2 with ⟨u,v⟩|s
  · simp only [answer,u,v,g.1]
  rw [answer,answer,←g.1,s,s]

theorem start : Same (save []) (table 0) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem entries (i : Key) (b : Bool) :
    Same (update (table i) b) (table (transition i b)) := by
  decide +revert +kernel

theorem outputs (i : Key) : answer (table i)=flag i := by decide +revert +kernel

theorem tracks (i : Key) (x : Register) (h : Same x (table i)) (w : Word) :
    Same (w.foldl update x) (table (w.foldl transition i)) := by
  induction w generalizing x i with
  | nil => exact h
  | cons b w ih => exact ih _ _ (trans (forward h _) (entries ..))

theorem correct (w : Word) : flag (w.foldl transition 0)=true ↔ marked w := by
  have t := tracks _ _ start w
  rw [sequence] at t
  rw [←outputs,←sameAnswer t,final]

end Rule30.Rotor.Front.Pair.Compass.Pilot
