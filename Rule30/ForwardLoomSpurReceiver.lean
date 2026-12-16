import Rule30.ForwardLoomSpurWalker
import Rule30.HiddenTileHollyNineProgram

/-! A separate stationary Rule 30 receiver for any supplied bit
stream. The stream is part of the western control. No autonomous
connection to the moving source is assumed. -/
namespace Rule30.ForwardLoom.Spur.Receiver
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def encode : Meter → Phase
  | none => 4
  | some (r,false) => ⟨r.val,by omega⟩
  | some (r,true) => ⟨r.val+5,by omega⟩

def decode (i : Phase) : Meter :=
  if i=4 then none else if i.val<4 then some (residue i.val,false)
    else some (residue (i.val-5),true)

theorem inverse (r : Meter) : decode (encode r)=r := by
  cases r with
  | none => rfl
  | some z =>
    rcases z with ⟨a,b⟩
    decide +revert +kernel

theorem visible (r : Meter) : encode r=4 ↔ r=none := by
  constructor
  · intro h;rw [←inverse r,h];rfl
  rintro rfl;rfl

def tables (t : Fin 4) (b : Bits) : Program.Tables :=
  fun k i => encode (tick t (decode i) (mark (k%8) (b k)))

def row (t : Fin 4) (b : Bits) :=
  place (supply (Program.feed (tables t b)) 0) (encode fresh)

theorem ready (t : Fin 4) (b : Bits) :
    Program.Loaded (row t b) (tables t b) (encode fresh) := initial _ _ _

theorem value (t : Fin 4) (b : Bits) (k : Nat) :
    Program.value (tables t b) (encode fresh) k=encode (count t b k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Program.value,ih,tables,inverse,count]

theorem sounds (t : Fin 4) (b : Bits) (u : Nat) :
    detector.fires (run (row t b) u) ↔ ∃k,u=1228700*k+952 ∧ count t b k=none := by
  rw [(Program.Loaded.alarm (ready t b) u).2,Program.signal]
  simp only [value,visible]

theorem heartbeat (t : Fin 4) (b : Bits) (k : Nat) :
    run (row t b) (1228700*k+1438) sensor=false ↔ count t b k=none := by
  rw [Program.Loaded.heartbeat (ready t b),value,decide_eq_false_iff_not,
    Ne,Decidable.not_not,visible]

theorem supplied {n : Nat} (p : DoubleRelay.Bobbin.Weave.Counter.Program (Fin n))
    (s : Two.Config (Fin n)) :
    (∃u,detector.fires (run (row (control n) (Walker.stream p s)) u)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←Walker.exact,detects]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨k,_,e⟩ := (sounds _ _ _).mp h
    exact ⟨k,e⟩
  rintro ⟨k,h⟩
  exact ⟨_,(sounds _ _ _).mpr ⟨k,rfl,h⟩⟩

end Rule30.ForwardLoom.Spur.Receiver
