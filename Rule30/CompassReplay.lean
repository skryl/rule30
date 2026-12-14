import Rule30.CompassShort

/-!
An actual program stores both command bits and the measured
value at each pass. The same suffix gives the entire word that
entered this pass, including all earlier commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Archive (shift_run shift_prepend restore restore_eq address previous)
open Watched (Top)

theorem Command.untouched (o : Command) (s : Nat) :
    o.tag s >>> 2634=evolve s 953 := by
  have e : o.tag s >>> 2634=evolve (prepend s) 953 >>> 2634 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,o.tag_bit,if_neg (by omega),
      decide_eq_false (by omega),Bool.and_false,Bool.xor_false]
  rw [e,shift_run,shift_prepend]

theorem Command.skip (o : Command) (s : Nat) : o.next s >>> 2634=evolve s 2634 := by
  rw [Command.next,shift_run,o.untouched,←evolve_add]

theorem Command.rewind (o : Command) (s : Nat) : previous (o.next s)=s := by
  rw [previous,o.skip,restore_eq]

theorem Command.grows (o : Command) {s k : Nat} (h : Top s k) :
    Top (o.next s) (k+2634) := by
  have u := Archive.top_run h 2634
  rw [←o.skip] at u
  constructor
  · have e := u.1
    rw [Nat.testBit_shiftRight,Nat.add_comm] at e
    exact e
  intro i hi
  have e := u.2 (i-2634) (by omega)
  rwa [Nat.testBit_shiftRight,show 2634+(i-2634)=i by omega] at e

theorem unbounded (p : Program) {w k : Nat} (h : Top w k) (n : Nat) :
    Top (history p (startWord w) n) (k+202+2634*n) := by
  induction n with
  | zero => exact Archive.unbounded h 0
  | succ n ih => rw [history,Nat.mul_succ,← Nat.add_assoc];exact (p n).grows ih

def back (age z : Nat) := restore (1681+2634*age) z
def recoverWord (v : Nat) := restore 953 (v >>> 657)

def recoverOp (v : Nat) : Command :=
  let s := recoverWord v
  let mode := v.testBit 1 ^^ (evolve (prepend s) 953).testBit 1978
  let datum := if mode then v.testBit 0 else v.testBit 0 ^^ bitAt s
  ⟨mode,datum⟩

theorem partialWord (o : Command) (s : Nat) :
    recoverWord (o.tag s >>> 1977)=s := by
  rw [recoverWord,←Nat.shiftRight_add,show 1977+657=2634 by decide,o.untouched,restore_eq]

theorem partialOp (o : Command) (s : Nat) :
    recoverOp (o.tag s >>> 1977)=o := by
  have f : (o.tag s >>> 1977).testBit 0=o.value s := by
    rw [Nat.testBit_shiftRight,Nat.add_zero,o.tag_bit,if_pos rfl]
  have g : (o.tag s >>> 1977).testBit 1=((evolve (prepend s) 953).testBit 1978 ^^ o.replace) := by
    rw [Nat.testBit_shiftRight,o.tag_bit,if_neg (by decide),decide_eq_true rfl,Bool.and_true]
  unfold recoverOp
  rw [partialWord,f,g]
  simp only [Bool.xor_comm _ o.replace,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  cases o with
  | mk m d => cases m <;> cases d <;> simp [Command.value,Command.result]

theorem suffix (p : Program) (s n age : Nat) :
    history p s (n+1+age) >>> address age =
      evolve ((p n).tag (history p s n) >>> 1977) (1681+2634*age) := by
  induction age with
  | zero =>
    rw [Nat.add_zero,address,Nat.mul_zero,Nat.add_zero,Nat.add_zero,history,Command.next,shift_run]
  | succ age ih =>
    rw [←Nat.add_assoc,history,show address (age+1)=2634+address age by unfold address;omega,
      Nat.shiftRight_add,Command.skip,shift_run,ih,←evolve_add,Nat.mul_succ,Nat.add_assoc]

theorem saved (p : Program) (s n age : Nat) :
    let z := history p s (n+1+age)
    let v := back age (z >>> address age)
    recoverWord v=history p s n ∧ recoverOp v=p n ∧ v.testBit 0=answer p s n := by
  dsimp only
  rw [back,suffix,restore_eq,partialWord,partialOp,Nat.testBit_shiftRight,
    Nat.add_zero,Command.tag_bit,if_pos rfl]
  exact ⟨rfl,rfl,rfl⟩

theorem previousOp (o : Command) (s : Nat) :
    recoverOp (back 0 (o.next s >>> 1977))=o := by
  rw [back,Nat.mul_zero,Nat.add_zero,Command.next,shift_run,restore_eq,partialOp]

theorem injective {o d : Command} {s t : Nat} (same : o.next s=d.next t) :
    o=d ∧ s=t := by
  constructor
  · rw [←previousOp o s,same,previousOp]
  rw [←o.rewind s,same,d.rewind]

theorem physical (p : Program) (w n age : Nat) :
    let z := history p (startWord w) (n+1+age)
    let v := back age (z >>> address age)
    let x := short p (n+1+age) w
    Packed (epoch x (n+1+age)) 0 z ∧
    Packed (epoch x n) 0 (recoverWord v) ∧ recoverOp v=p n ∧
    v.testBit 0=run x (2634*n+953) 296 := by
  obtain ⟨a,b,c⟩ := saved p (startWord w) n age
  have e := short_active p w (show n<n+1+age by omega)
  dsimp only
  rw [a,c,e.observe.2.2.2.2.2.1]
  exact ⟨(runFinite p _ _ _ _ (Nat.le_refl _)).2,e.2,b,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
