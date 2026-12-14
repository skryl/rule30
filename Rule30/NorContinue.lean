import Rule30.NorRetain

/-!
One physical edit, then no further edits. Changing the computed
selector, or changing only the left command on a high-selector
pass, exchanges all future destinations on the periodic tail.
-/
namespace Rule30.NorDual
open Forward
open NorPacket (at37 alternating)

set_option maxRecDepth 3200

/-- The fixed left background repeats Flip then Hold in order
of increasing site index. -/
def background (i : Int) :=
  let k := (-i-1).toNat / 456
  let c : Op := if k%2=0 then 2 else 1
  (packet c).testBit (455-(-i-1).toNat%456)

theorem periodic (i : Int) (hi : i < 0) : background (i-912) = background i := by
  unfold background
  simp only [show (-(i-912)-1).toNat/456%2=(-i-1).toNat/456%2 by omega,
    show (-(i-912)-1).toNat%456=(-i-1).toNat%456 by omega]

theorem tails (xs : List (Gate × Bool)) (s : Bool) :
    let r := seed (expand (alternating xs)) s
    (∀ i < -912*(xs.length:Int), r i = background i) ∧
    ∀ i ≥ 4, r i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ge : xs.length ≤ (-i-1).toNat/456/2 := by omega
    have ho : compile (expand (alternating xs)) ((-i-1).toNat/456) =
        (if (-i-1).toNat/456%2=0 then 2 else 1) := by
      rw [compile,expand]
      split
      · decide
      rw [alternating,List.getElem?_eq_none ge]
      decide
    simp only [seed,Packet.Machine.initial,hn,if_true,show reader.width=456 by rfl,ho]
    rfl
  intro i hi
  simp only [seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    Plan.Packed.ones_bit,show reader.size=4 by rfl,
    decide_eq_false (show ¬i.toNat<4 by omega),Bool.and_false]

variable {r : Row} {x : Bool} {p : Program} {k : Nat}

theorem unchanged (h : Ready r (site k) x (codes p k)) :
    prepared r (site k) x x = run r 210 := by
  rw [prepared,NorPacket.unchanged37 h,NorPacket.unchanged10 h,← run_add,← run_add]

theorem observed (h : Ready r (site k) x (codes p k)) :
    NorSweep.Gate (run r 215) (site k-91) (!x) false ∧
    NorSweep.Gate (run r 215) (site k-105) x false := by
  have q := read h (head _ _) x x false false
  rw [fixed h (head _ _),unchanged h] at q
  simpa only [← run_add,Bool.false_xor] using q

theorem advance {u : Row} {t : Nat}
    (h : Ready (run u t) (site k-144) x (fun i => codes p k (i+1))) :
    Ready (run u (t+312)) (site (k+1)) (value (p k).1 x (p k).2) (codes p (k+1)) := by
  have a := Forward.next h
  have e : (fun i => codes p k (i+1+1)) = codes p (k+1) := by
    funext i
    simp only [codes,show i+1+1+2*k=i+2*(k+1) by omega]
  rw [← run_add,show site k-144-144=site (k+1) by unfold site;omega,Nat.zero_add,operation,e] at a
  exact a

def edited (r : Row) (j : Int) (x command : Bool) :=
  if command then put (run r 210) (j-110) true
  else NorPacket.change r j true (!x)

def remaining (command : Bool) := if command then 102+312 else NorPacket.delay true + 312

/-- The command intervention is made on a pass where it changes
the outgoing operand. The selector intervention always changes it. -/
theorem altered (h : Ready r (site k) x (codes p k)) (command : Bool)
    (high : command = true → x = true) :
    Ready (run (edited r (site k) x command) (remaining command))
      (site (k+1)) (value (p k).1 (!x) (p k).2) (codes p (k+1)) := by
  cases command with
  | false =>
    have u := NorPacket.resume h true (!x)
    rw [head,show act 2 (!x) = !x by cases x <;> decide] at u
    rw [edited,if_neg (by decide : ¬false=true),remaining,if_neg (by decide : ¬false=true)]
    exact advance (u:=NorPacket.change r (site k) true (!x)) (t:=NorPacket.delay true)
      (p:=p) (k:=k) (x:=!x) u
  | true =>
    have e : loaded r (site k) x x false true = edited r (site k) x true := by
      have z := (slots h (head _ _) x x).1
      rw [unchanged h] at z
      have quiet : put (run r 210) (site k-96) false = run r 210 := by
        funext i
        rw [put]
        split
        · rename_i eq;rw [eq,z]
        rfl
      rw [loaded,unchanged h,load,edited,if_pos rfl,quiet]
    have u := complete h (head _ _) x x false true
    have v := advance (p:=p) (k:=k) (x:=carry x true)
      (u:=loaded r (site k) x x false true) (t:=102) u
    rw [e,show carry x true = !x by rw [high rfl];decide] at v
    exact v

/-- Single intervention on the repeating background. At every
later stage the two initial targets are 00 as before, but which
of the two becomes high has changed forever. -/
theorem forever (xs : List (Gate × Bool)) (s command : Bool) (k m : Nat)
    (late : xs.length ≤ k) (high : command = true → eval (alternating xs) s k = true) :
    let p := alternating xs
    let u := edited (run (seed (expand p) s) (tick k)) (site k) (eval p s k) command
    let d := remaining command+624*m
    let i := site (k+1+m)
    let v := eval p s (k+1+m)
    run u (d+210) (i-96) = false ∧ run u (d+210) (i-110) = false ∧
    NorSweep.Gate (run u (d+215)) (i-91) v false ∧
    NorSweep.Gate (run u (d+215)) (i-105) (!v) false := by
  intro p u d i v
  have a := (ordinary p s).ready k
  rw [actual,computed,show (ordinary p s).program = p by rfl] at a
  have start := altered a command high
  have step (r : Row) (n : Nat) (ok : Ready r (site n) (!eval p s n) (codes p n))
      (le : xs.length ≤ n) :
      Ready (run r 624) (site (n+1)) (!eval p s (n+1)) (codes p (n+1)) := by
    have b := Forward.next ok
    rw [head,show act 2 (!eval p s n) = !eval p s n by cases eval p s n <;> decide] at b
    have c := advance (p:=p) (k:=n) (x:=!eval p s n) (u:=r) (t:=312) b
    have eq : p n = (3,false) := by rw [show p = alternating xs by rfl,alternating,List.getElem?_eq_none le];rfl
    rw [eval,eq]
    rw [eq] at c
    have z : ∀ v, value 3 (!v) false = !value 3 v false := by decide
    rw [z] at c
    exact c
  have ready (l : Nat) :
      Ready (run u (remaining command+624*l)) (site (k+1+l)) (!eval p s (k+1+l))
        (codes p (k+1+l)) := by
    induction l with
    | zero =>
      have eq : p k = (3,false) := by rw [show p = alternating xs by rfl,alternating,List.getElem?_eq_none late];rfl
      rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,eval,eq]
      rw [eq,show value 3 (!eval p s k) false = !value 3 (eval p s k) false by
        cases eval p s k <;> decide] at start
      exact start
    | succ l ih =>
      rw [show remaining command+624*(l+1)=remaining command+624*l+624 by omega,run_add]
      exact step _ (k+1+l) ih (by omega)
  have t := ready m
  have q := slots t (head _ _) (!v) (!v)
  rw [unchanged t,← run_add] at q
  have end_ := observed t
  rw [← run_add,Bool.not_not] at end_
  exact ⟨q.1,q.2,end_⟩

end Rule30.NorDual
