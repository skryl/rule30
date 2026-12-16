import Rule30.CopperGuardBatch

/-!
Packet-level reductions for the three phases. The repeated
blocks are consumed in full before the generated outputs.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open Siren (packet after plain write Tape)

theorem silence (i : Nat) (h : i%3=2) : write tag i (some true)=[] := by
  have f : Bell.phase tag i=⟨2,by decide⟩ := Fin.ext h
  rw [write,Siren.active,f];rfl

theorem alarm (i : Nat) (h : i%3=0) : write tag i (some true)=[none] := by
  have f : Bell.phase tag i=⟨0,by decide⟩ := Fin.ext h
  rw [write,Siren.active,f];rfl

theorem produce (i : Nat) (h : i%3=1) : write tag i (some true)=plain wordOut := by
  have f : Bell.phase tag i=⟨1,by decide⟩ := Fin.ext h
  rw [write,Siren.active,f];rfl

theorem skip (i k : Nat) (u : Tape) :
    after (packet tag i (plain (zeros k)++u)) (4*k) = packet tag (i+k) u := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4+4*k by omega,Siren.add _ 4]
    change after (after (packet tag i (some false::(plain (zeros k)++u))) 4) _=_
    rw [Siren.cycle,show write tag i (some false)=[] from rfl,List.append_nil,ih,
      show i+1+k=i+(k+1) by omega]

theorem triple (i : Nat) (u : Tape) (a b c : Bool) :
    after (packet tag i (plain [a,b,c]++u)) 12 =
      packet tag (i+3) (u++(write tag i (some a)++write tag (i+1) (some b)++
        write tag (i+2) (some c))) := by
  change after (packet tag i (some a::some b::some c::u)) (4+(4+4))=_
  rw [Siren.add _ 4,Siren.cycle,List.cons_append,List.cons_append,Siren.add _ 4,
    Siren.cycle,List.cons_append,Siren.cycle]
  simp only [List.append_assoc]

theorem snoc {α : Type} (u : List α) (k : Nat) : rep u k++u=rep u (k+1) := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,List.append_assoc,ih];rfl

theorem blocks (r i d : Nat) (p : i%3=d) (w : Word) (v u : Tape)
    (one : ∀ (m : Nat), m%3=d → ∀ z, after (packet tag m (plain w++z)) 12 =
      packet tag (m+3) (z++v)) :
    after (packet tag i (plain (rep w r)++u)) (12*r)=
      packet tag (i+3*r) (u++rep v r) := by
  induction r generalizing i u with
  | zero => simp [rep,plain,Siren.after,iterateSource]
  | succ r ih =>
    rw [rep,show plain (w++rep w r)=plain w++plain (rep w r) from List.map_append,
      List.append_assoc,show 12*(r+1)=12+12*r by omega,Siren.add _ 12,one i p,
      List.append_assoc,ih _ (by omega),List.append_assoc,
      show i+3+3*r=i+3*(r+1) by omega];rfl

theorem written (r : Nat) : rep (plain wordOut) r=plain (rep wordOut r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rep,rep,ih,plain,plain,plain,List.map_append]

theorem flags (r : Nat) : rep [none] r=Siren.train r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rep,ih,Siren.more];rfl

theorem generate (i r : Nat) (h : i%3=0) (u : Tape) :
    after (packet tag i (plain (rep wordIn r)++u)) (12*r)=
      packet tag (i+3*r) (u++plain (rep wordOut r)) := by
  rw [←written]
  apply blocks r i 0 h
  intro m p z
  rw [wordIn,triple,produce _ (by omega)]
  rfl

theorem mark (i r : Nat) (h : i%3=2) (u : Tape) :
    after (packet tag i (plain (rep wordOut r)++u)) (12*r)=
      packet tag (i+3*r) (u++Siren.train r) := by
  rw [←flags]
  apply blocks r i 2 h
  intro m p z
  rw [wordOut,triple,silence _ p,alarm _ (by omega)]
  rfl

theorem echo (i : Nat) (h : i%3=1) (j : Nat) :
    after (packet tag i (trainOut j)) 12 = packet tag (i+3) (trainOut j) := by
  have f : trainOut j = plain wordOut++plain (rep wordOut (3*j)) := List.map_append
  rw [f,wordOut,triple,produce _ h,silence _ (by omega)]
  change packet tag (i+3) (plain (rep wordOut (3*j))++plain wordOut)=_
  rw [←show plain (rep wordOut (3*j)++wordOut)=
    plain (rep wordOut (3*j))++plain wordOut from List.map_append,snoc]
  exact congrArg (packet tag (i+3)) f

end Rule30.Copper.GuardBatch
