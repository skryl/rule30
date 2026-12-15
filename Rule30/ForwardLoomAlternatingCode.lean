import Rule30.ForwardLoomAlternatingSource

/-! A single Toggle launcher is used for every input. The literal
aligned fields supply only the number of periods on each side. -/
namespace Rule30.ForwardLoom.Alternating
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (mark allows)

def fixedWord := Relay.tape 0 true
def encode : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start w := (Toggle.code (Shutter.read w).1 (Shutter.read w).2).start fixedWord
  data w := (Toggle.code (Shutter.read w).1 (Shutter.read w).2).data fixedWord

theorem data (n m : Nat) :
    encode.data (tape n m)=(Toggle.code n m).data fixedWord := by
  dsimp only [encode]
  rw [parse]

theorem placement (n m : Nat) :
    encode.row (tape n m)=(Toggle.code n m).row fixedWord := by
  have e (w : List Bool) : encode.row w=(Toggle.code (Shutter.read w).1 (Shutter.read w).2).row fixedWord := rfl
  rw [e,parse]

theorem row (n m : Nat) : encode.row (tape n m)=Toggle.line 0 true n m := by
  rw [placement,fixedWord,Toggle.placed]

theorem equivalence (n m : Nat) :
    Halts CTS.next Trim.exampleTable.marked (CTS.initial Trim.exampleTable.prog (tape n m)) ↔
      Prefix.alarm.eventually (encode.row (tape n m)) := by
  change Trim.fires _ ↔ _
  rw [markedIff,placement,fixedWord,Toggle.criterion]
  simp

theorem timing (n m : Nat) :
    (allows n m → (Trim.event (tape n m) (n+1) ∧ ∀ i≤n, ¬Trim.event (tape n m) i) ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first (encode.row (tape n m)) (832+286*n)) ∧
    (¬allows n m → ¬Trim.fires (tape n m) ∧ ¬rings (encode.row (tape n m))) := by
  rw [row]
  have p := Toggle.schedule 0 true n m
  rw [show 832+286*n=Toggle.due (Relay.depth 0) n+16 by
      dsimp [Toggle.due,Relay.depth];omega]
  exact ⟨fun h => ⟨first h,p.1 ⟨rfl,h⟩⟩,
    fun h => ⟨mt (markedIff n m).mp h,p.2 (fun f => h f.2)⟩⟩

theorem patches (N : Nat) (start : Fin N) (read : Fin N → Bool → Fin N) (done : Fin N → Bool)
    (ok : ∀ n m, done ((encode.data (tape n m)).foldl read start)=true ↔
      Prefix.alarm.eventually (encode.row (tape n m))) : False := by
  apply Toggle.nonregular 0 N start read done
  intro n m
  have y := ok n m
  rw [data,placement] at y
  exact y

theorem source (N : Nat) (start : Fin N) (read : Fin N → Bool → Fin N) (done : Fin N → Bool)
    (ok : ∀ n m, done ((tape n m).foldl read start)=true ↔ Trim.fires (tape n m)) :
    False := by
  let f (i : Nat) := (Trim.input (left (2*i) false)).foldl read start
  have apart (i j : Nat) (e : i<j) (q : f i=f j) : False := by
    have a := (ok (2*i) (2*i)).mpr ((markedIff ..).mpr
      (Or.inr ⟨rfl,by omega⟩))
    dsimp [f] at q
    rw [tape,List.foldl_append,List.foldl_append,q,←List.foldl_append,←List.foldl_append,←List.append_assoc] at a
    have b := (markedIff _ _).mp ((ok (2*j) (2*i)).mp a)
    dsimp [allows] at b
    omega
  have inject (i j : Nat) (q : (f i).val=(f j).val) : i=j := by
    rcases Nat.lt_trichotomy i j with e|e|e
    · exact False.elim (apart i j e (Fin.ext q))
    · exact e
    exact False.elim (apart j i e (Fin.ext q.symm))
  have h := Triad.numbers (fun i => (f i).val) (N+1) N (fun i _ => (f i).isLt)
    (fun i j _ _ => inject i j)
  omega

end Rule30.ForwardLoom.Alternating
