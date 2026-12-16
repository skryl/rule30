import Rule30.CopperGuardSentinelMirage

/-!
One bit regenerates itself forever. Between consecutive source
commands the physical row passes through the exact empty age
for the later command. The false indication occurs every time.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age body parse)
open Queue.Flare.Focus.Path (live state successor)

def echo : Program := ⟨1,by decide,fun _ => [true]⟩

theorem regenerates (i : Nat) : state echo [true] i=CTS.initial echo [true] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [successor,ih];rfl

theorem persists (i : Nat) : live echo [true] i := by
  intro j _ h
  rw [regenerates] at h
  exact List.cons_ne_nil _ _ (show [true]=[] from h)

theorem never : ¬Halts CTS.next CTS.halted (CTS.initial echo [true]) := by
  rintro ⟨i,h⟩
  exact persists (i+1) i (Nat.lt_succ_self _) h

theorem index (i : Nat) : key echo [true] i=150+24*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [keyNext,ih,Nat.mul_succ,Nat.add_assoc]

theorem interval (i : Nat) :
    strobe echo [true] i<mirage echo [true] (i+1) ∧
    mirage echo [true] (i+1)<strobe echo [true] (i+1) := by
  have h := date echo [true] i (persists i)
  have g := emptyAge echo [true] (i+1)
  rw [regenerates,show (CTS.initial echo [true]).tape=[true] from rfl] at h
  rw [keyNext] at g
  have s : age (key echo [true] i) (packed [true])<age (key echo [true] i+24) [] := by
    rw [age,age,Nat.pow_add,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by decide +kernel) (Nat.two_pow_pos _)
  exact ⟨by omega,(early echo [true] _ (persists _)).2⟩

theorem falseEmpty (i : Nat) :
    let p := echo
    let w := [true]
    let j := key p w (i+1)
    let u := mirage p w (i+1)
    ¬detects p w ∧
    Visit p w (key p w i) (strobe p w i) ∧ strobe p w i<u ∧
    u<strobe p w (i+1) ∧ Visit p w j (strobe p w (i+1)) ∧
    report p w (i+1) u ∧ bit p w (i+1) (oriented p w (i+1) u)=false ∧
    (∀ m k v, parse (carrier p w) m (film p w u) k v=true ↔ j=k ∧ v=[]) ∧
    (∀ d, ¬edge p w u d) ∧ ∀ k, ¬Visit p w k u :=
  ⟨mt (criterion _ _).mp never,(command _ _ _ _).mpr ⟨persists _,rfl⟩,(interval i).1,
    (interval i).2,(command _ _ _ _).mpr ⟨persists _,rfl⟩,(emptyReading _ _ _).1,
    (emptyReading _ _ _).2,emptyParse _ _ _,noEdge _ _ _,unvisited _ _ _ (persists _)⟩

end Rule30.Copper.GuardSentinel
