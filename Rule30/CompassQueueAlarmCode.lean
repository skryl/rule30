import Rule30.CompassQueueBoundary

/-!
Absolute-site tests on the unmodified Queue encoding. In the one-rule
example a tape containing a one cannot empty. Use *only* such tapes to
look for false alarms. The tests read four consecutive sites on a row
or four consecutive ticks at one site, starting at any physical tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
open Pulse (Word)
open CTS (Config initial halted next)
open Ruler (frame)
open Plan.Packed (ones)

theorem nonempty {w : Word} (h : true ∈ w) :
    ¬Halts next halted (initial repeatOne w) := by
  have step (c : Config repeatOne) (e : true ∈ c.tape) : true ∈ (next c).tape := by
    rw [next]
    split
    · exact e
    · rename_i b rest eq
      rw [eq] at e
      cases b
      · simpa using e
      · simp [repeatOne]
  have keeps (c : Config repeatOne) (e : true ∈ c.tape) (t : Nat) :
      true ∈ (iterateSource next c t).tape := by
    induction t generalizing c with
    | zero => exact e
    | succ t ih => exact ih _ (step c e)
  rintro ⟨t,done⟩
  have hit := keeps (initial repeatOne w) h t
  rw [halted] at done
  simp [done] at hit

theorem payload : data repeatOne = [true,true] := by
  have e : width repeatOne = 2 := by
    change max (Nat.log2 3) 0 + 1 = 2
    simp [Nat.log2]
  apply List.ext_getElem
  · rw [length, e]
    rfl
  intro n hn hr
  have u := cell repeatOne ⟨0,by decide⟩ n (by rw [e]; simpa using hr)
  rw [Nat.mul_zero,Nat.zero_add,List.getElem?_eq_getElem hn] at u
  change (data repeatOne)[n] = (signals [true]).testBit n at u
  rw [u]
  have : n=0 ∨ n=1 := by simp at hr; omega
  rcases this with rfl|rfl <;> change _ = true <;> decide +kernel

def seed := (panel repeatOne).e.seed

theorem seed_bit (j : Int) : seed j = decide (0 ≤ j ∧ j ≤ 3) := by
  change HeadSplit.header (data repeatOne).length (Watched.pack (data repeatOne)) j = _
  rw [payload]
  change HeadSplit.header 2 3 j = _
  by_cases h : 0 ≤ j ∧ j ≤ 3
  · rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> decide
  rw [HeadSplit.header,if_neg (by omega),if_neg (by omega),decide_eq_false h]

theorem stamped (w : Word) : stamp repeatOne w = 64*(body w+1)+1 := by
  rw [stamp,formula,Nat.pow_zero,Nat.one_mul,panel,payload]
  rfl

/-- A diagonal coordinate is only a proof device. Both arguments on
the left are ordinary physical time and absolute lattice position. -/
theorem orbit (w : Word) (t : Nat) (i : Int) :
    run ((code repeatOne).row w) t i =
      frame seed (stamp repeatOne w+t) (i-t) := by
  rw [encoded,prepared,Ruler.add]
  simp only [frame,Int.sub_add_cancel,seed]

def dt (vertical : Bool) (r : Nat) := if vertical then r else 0
def dx (vertical : Bool) (r : Nat) := if vertical then 0 else r

def sample (vertical : Bool) (x : Row) (t : Nat) (i : Int) (r : Nat) :=
  run x (t+dt vertical r) (i+dx vertical r)

def Hit (vertical : Bool) (x : Row) (i : Int) (t p : Nat) :=
  ∀ r < 4, sample vertical x t i r = p.testBit r

def Covered (i : Int) := ∀ (vertical : Bool) (p : Nat), p<16 →
  ∃ (w : Word) (t : Nat), true ∈ w ∧ Hit vertical ((code repeatOne).row w) i t p

/-! Bit-parallel certificates. A bit of the returned number gives
a witness in the indicated finite search. -/

def mask (width p : Nat) (columns : Nat → Nat) : Nat → Nat
  | 0 => ones width
  | r+1 =>
    let x := columns r
    mask width p columns r &&& (if p.testBit r then x else x ^^^ ones width)

theorem mask_sound {width p i n : Nat} {columns : Nat → Nat}
    (hi : i < width) (h : (mask width p columns n).testBit i = true) :
    ∀ r < n, (columns r).testBit i = p.testBit r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mask,Nat.testBit_and,Bool.and_eq_true] at h
    intro r hr
    by_cases eq : r=n
    · subst r
      cases e : p.testBit n <;> simpa [e,Nat.testBit_xor,hi] using h.2
    exact ih h.1 _ (by omega)

def anyMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => anyMask f n ||| f n

theorem anyMask_sound {f : Nat → Nat} {n i : Nat}
    (h : (anyMask f n).testBit i = true) : ∃ j<n, (f j).testBit i = true := by
  induction n with
  | zero => simp [anyMask] at h
  | succ n ih =>
    rw [anyMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,c⟩ := ih h
      exact ⟨j,by omega,c⟩
    exact ⟨n,by omega,h⟩

theorem ones_hit {v i n : Nat} (eq : v &&& ones n = ones n) (hi : i<n) :
    v.testBit i = true := by
  have h := congrArg (fun z => Nat.testBit z i) eq
  simpa [Nat.testBit_and,hi] using h

end Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
