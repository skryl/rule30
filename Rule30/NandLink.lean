import Rule30.Stride

/-!
An adjustable NAND link. Place a 15-cell receiving gate on the
left, any number of 272-cell spacers, and a 182-cell sending gate
on the right. The first NAND travels through the spacers at speed
−3/13. The second NAND consumes its raw bit and a third argument.

The finite certificates use a mixture of one-tick and three-tick
prefix bounds. No exterior cells are constrained.
-/
namespace Rule30.NandLink
open Packet Plan.Packed Stride

def nand (a b : Bool) := !(a && b)

def spacer : Nat :=
  0x5a6a594a7e8e5286a38da1b59373ad78dcf15e2a1c423197109ea5d5e7bdc169ef65

/-- The input c is the single site at offset 3. -/
def receiver (c : Bool) : Nat := if c then 11581 else 11573

/-- x is a single site. The other varying sites depend on y alone. -/
def sender (x y : Bool) : Nat :=
  0x2a90a86d78a97108c61c578a87109ef655a7bdc169ef65 ^^^
  (if x then 1 <<< 136 else 0) ^^^
  (if y then 0x7216a4beeffe949a80000000000000000000000000 else 0)

theorem literals (x y c : Bool) :
    sender x y ^^^ sender (!x) y = 1 <<< 136 ∧
    (sender x y ^^^ sender x (!y)).testBit 136 = false ∧
    receiver c ^^^ receiver (!c) = 1 <<< 3 := by decide +revert +kernel

/-- The first site carries the result. Both states share the
following two sites, and the high state certifies one extra zero. -/
def width (z : Bool) : Nat := if z then 4 else 3
def state (z : Bool) : Nat := if z then 5 else 4

def Signal (r : Row) (i : Int) (z : Bool) := Has r i (width z) (state z)

theorem Signal.bit {r : Row} {i : Int} {z : Bool} (h : Signal r i z) : r i = z := by
  have eq := h 0 (by cases z <;> decide)
  cases z <;> simpa [state] using eq.symm

/-- The receiver and n untouched spacers end just before i. -/
def Tape (r : Row) (i : Int) (c : Bool) : Nat → Prop
  | 0 => Has r (i-15) 15 (receiver c)
  | n+1 => Has r (i-272) 272 spacer ∧ Tape r (i-272) c n

private def size (p : Fin 3) : Nat := if p.val = 2 then 272 else 15
private def block (p : Fin 3) : Nat :=
  if p.val = 2 then spacer else receiver (p.val == 1)

private def sendPlan (x y : Bool) : List Bool :=
  parse (match x,y with
  | false,false => "333333333313333333333313333333313333331333333333"
  | false,true  => "33133333333133333333133313333133333333113333333333"
  | true,false  => "333333333333333333333313333133333333113333333333"
  | true,true   => "331333333333333333311333333333333133333333333333")

private def stepPlan (z : Bool) : List Bool :=
  parse (if z then "133133333333333333333333333333333333333333333333333333333333333333333333333"
    else "131333333333333333333333333333333333333333333333333333333333333333333333333")

private def span (slow : Bool) : Nat := if slow then 221 else 136
private def count (slow x : Bool) : Nat := if slow then 272 + width x else 182
private def source (slow x y : Bool) : Nat :=
  if slow then join 1 272 spacer (state x) else sender x y
private def result (slow x y : Bool) := if slow then x else nand x y
private def plan (slow x y : Bool) := if slow then stepPlan x else sendPlan x y

private theorem fits (slow x y : Bool) : elapsed (plan slow x y) = span slow := by
  decide +revert +kernel

set_option maxHeartbeats 6000000 in
private theorem change (slow x y : Bool) (p : Fin 3) :
    checkSteps (join 1 (size p) (block p) (state (result slow x y)))
      (size p+width (result slow x y)) (size p+count slow x)
      (join 1 (size p) (block p) (source slow x y)) (plan slow x y) = true := by
  decide +revert +kernel

private theorem guard (p : Fin 3) :
    agree (size p) (evolve (join 1 (size p) (block p) spacer) 136) (block p) = true ∧
    agree (size p) (evolve (join 1 (size p) (block p) (join 1 272 spacer spacer)) 221)
      (block p) = true := by
  decide +revert +kernel

variable {r : Row} {i : Int} {c x y z slow : Bool} {n : Nat}

private def Prior (r : Row) (i : Int) (p : Fin 3) :=
  Has r (i-size p) (size p) (block p)

private theorem Tape.last (h : Tape r i c n) : ∃ p, Prior r i p := by
  cases n with
  | zero =>
    rw [Tape] at h
    cases c
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  | succ n => rw [Tape] at h; exact ⟨2,h.1⟩

private theorem before {p : Fin 3} {m b : Nat} (h : Prior r i p) (v : Has r i m b) :
    Has r (i-size p) (size p+m) (join 1 (size p) (block p) b) := by
  unfold Prior at h
  exact h.append (by rw [Int.sub_add_cancel]; exact v)

private theorem guard_step {p : Fin 3} (h : Prior r i p)
    (w : Has r i 272 spacer) (right : slow = true → Has r (i+272) 272 spacer) :
    Prior (run r (span slow)) (i+span slow) p := by
  unfold Prior
  rw [show i+↑(span slow)-↑(size p) = i-↑(size p)+↑(span slow) by omega]
  cases slow with
  | false =>
    exact ((before h w).after (m:=size p) 136 (by omega)).replace (Nat.le_refl _) (guard p).1
  | true =>
    have pair := w.append (m:=272) (b:=spacer) (right rfl)
    exact ((before h pair).after (m:=size p) 221 (by omega)).replace
      (Nat.le_refl _) (guard p).2

private theorem Tape.keep (h : Tape r i c n) (right : slow = true → Has r i 272 spacer)
    (front : ∀ p, Prior r i p → Prior (run r (span slow)) (i+span slow) p) :
    Tape (run r (span slow)) (i+span slow) c n := by
  induction n generalizing i with
  | zero =>
    rw [Tape] at h ⊢
    cases c
    · exact front 0 h
    · exact front 1 h
  | succ n ih =>
    rw [Tape] at h ⊢
    refine ⟨front 2 h.1,?_⟩
    rw [show i+↑(span slow)-272 = i-272+↑(span slow) by omega]
    exact ih h.2 (fun _ => h.1)
      (fun _ pr => guard_step pr h.1 (by rw [Int.sub_add_cancel]; exact right))

private theorem advance (src : Has r i (count slow x) (source slow x y)) (p : Fin 3)
    (hp : Prior r i p) :
    Prior (run r (span slow)) (i+span slow) p ∧
    Signal (run r (span slow)) (i+span slow) (result slow x y) := by
  have ok := sound (before hp src) (change slow x y p)
  rw [fits] at ok
  have both := Has.split (n:=size p) (m:=width (result slow x y)) ok
  rw [show i-↑(size p)+↑(span slow)+↑(size p) = i+↑(span slow) by omega] at both
  refine ⟨?_,both.2⟩
  unfold Prior
  rw [show i+↑(span slow)-↑(size p) = i-↑(size p)+↑(span slow) by omega]
  exact both.1

private theorem transfer (h : Tape r i c n) (src : Has r i (count slow x) (source slow x y)) :
    Tape (run r (span slow)) (i+span slow) c n ∧
    Signal (run r (span slow)) (i+span slow) (result slow x y) := by
  obtain ⟨p,hp⟩ := h.last
  refine ⟨h.keep ?_ (fun q hq => (advance src q hq).1),(advance src p hp).2⟩
  intro hslow
  subst slow
  exact (Has.split (n:=272) (m:=width x) (a:=spacer) (b:=state x) src).1

/-- The launch consumes the sender and leaves every spacer and the
receiving gate in their original shapes, translated by 136 sites. -/
theorem launch (h : Tape r i c n) (src : Has r i 182 (sender x y)) :
    Tape (run r 136) (i+136) c n ∧ Signal (run r 136) (i+136) (nand x y) :=
  transfer (slow:=false) (x:=x) (y:=y) h src

/-- Rebuild the signal 51 sites farther left, consuming one spacer. -/
theorem hop (h : Tape r i c (n+1)) (sig : Signal r i z) :
    Tape (run r 221) (i-51) c n ∧ Signal (run r 221) (i-51) z := by
  rw [Tape] at h
  have source := h.1.append (m:=width z) (b:=state z)
    (by rw [show i-272+↑(272:Nat) = i by omega]; exact sig)
  rw [show i-51 = i-272+↑(span true) by simp [span]; omega]
  exact transfer (slow:=true) (x:=z) (y:=false) h.2 source

theorem travel (k : Nat) (h : Tape r i c (n+k)) (sig : Signal r i z) :
    Tape (run r (221*k)) (i-51*k) c n ∧ Signal (run r (221*k)) (i-51*k) z := by
  induction k generalizing r i with
  | zero => simpa [run] using And.intro h sig
  | succ k ih =>
    obtain ⟨t,s⟩ := hop h sig
    rw [show 221*(k+1) = 221+221*k by omega,run_add,show i-51*↑(k+1) = i-51-51*k by omega]
    exact ih t s

private def receivePlan (z : Bool) := parse (if z then "33331" else "13333")
private def seen (c z : Bool) := if c then (if z then 0 else 4) else 2
private def length (c z : Bool) := if c || z then 3 else 2

private theorem receive_ok (c z : Bool) :
    elapsed (receivePlan z) = 13 ∧
    checkSteps (seen c z) (length c z) 18 (join 1 15 (receiver c) (state z))
      (receivePlan z) = true := by decide +revert +kernel

private theorem final_tick (h : Has r i (length c z) (seen c z)) :
    step r (i+1) = nand z c := by
  have a := h 0 (by cases c <;> cases z <;> decide)
  have b := h 1 (by cases c <;> cases z <;> decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [show (↑(1:Nat):Int) = 1 by rfl] at b
  rw [step,Int.add_sub_cancel,← a,← b]
  cases c <;> cases z
  · cases r (i+1+1) <;> decide
  all_goals
    have d := h 2 (by decide)
    rw [show i+1+1 = i+↑(2:Nat) by omega,← d]
    decide

/-- The receiving gate needs only the raw bit and two common guard
sites. In particular, no aspect of the original arguments other than z
can be consulted by this gate. -/
theorem receive (h : Tape r i c 0) (sig : Has r i 3 (state z)) :
    run r 14 (i-1) = nand z c := by
  rw [Tape] at h
  have strip := h.append (m:=3) (b:=state z)
    (by rw [show i-15+↑(15:Nat) = i by omega]; exact sig)
  have mid := sound strip (receive_ok c z).2
  rw [(receive_ok c z).1] at mid
  rw [show i-1 = i-15+↑(13:Nat)+1 by omega]
  exact final_tick mid

/-- Any intermediate observation reads the very same Boolean
value. The transport speed is −51/221 = −3/13. -/
theorem sample (h : Tape r i c n) (src : Has r i 182 (sender x y)) (k : Nat) (hk : k ≤ n) :
    run r (136+221*k) (i+136-51*k) = nand x y := by
  obtain ⟨t,s⟩ := launch h src
  rw [run_add]
  exact (travel (n:=n-k) k (by rw [Nat.sub_add_cancel hk]; exact t) s).2.bit

/-- One physical orbit implements both gates for every separation.
The initial receiver begins at i − 272n − 15. -/
theorem delayed (h : Tape r i c n) (src : Has r i 182 (sender x y)) :
    run r (150+221*n) (i+135-51*n) = nand (nand x y) c := by
  obtain ⟨t,s⟩ := launch h src
  obtain ⟨last,v⟩ := travel (n:=0) n (by rw [Nat.zero_add]; exact t) s
  have bound : 3 ≤ width (nand x y) := by cases nand x y <;> decide
  have lo : Has _ _ 3 (state (nand x y)) :=
    fun j hj => v j (Nat.lt_of_lt_of_le hj bound)
  have done := receive last lo
  rwa [← run_add,← run_add,show 136+(221*n+14)=150+221*n by omega,
    show i+136-51*n-1=i+135-51*n by omega] at done


/-- An unending periodic left background in place of a receiver. -/
def Rail (r : Row) (i : Int) :=
  ∀ k : Nat, Has r (i-272*k-272) 272 spacer

private theorem Rail.advance (h : Rail r i)
    (src : Has r i (count slow x) (source slow x y)) :
    Rail (run r (span slow)) (i+span slow) ∧
    Signal (run r (span slow)) (i+span slow) (result slow x y) := by
  have front : Prior r i 2 := by
    have a := h 0
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at a
    exact a
  have eq := NandLink.advance src 2 front
  refine ⟨?_,eq.2⟩
  intro k
  have before : Prior r (i-272*k) 2 := h k
  cases k with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact eq.1
  | succ k =>
    have first : Has r (i-272*↑(k+1)) 272 spacer := by
      rw [show i-272*↑(k+1) = i-272*k-272 by omega]
      exact h k
    have more : slow = true → Has r (i-272*↑(k+1)+272) 272 spacer := by
      rw [show i-272*↑(k+1)+272 = i-272*k by omega]
      intro hs
      cases k with
      | zero =>
        rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
        subst slow
        exact (Has.split (n:=272) (m:=width x) (a:=spacer) (b:=state x) src).1
      | succ l =>
        rw [show i-272*↑(l+1) = i-272*l-272 by omega]
        exact h l
    rw [show i+↑(span slow)-272*↑(k+1) = i-272*↑(k+1)+↑(span slow) by omega]
    exact guard_step before first more

/-- This is one infinite orbit for both inputs. The carrier maintains
a raw observation every 221 ticks without any external refresh. -/
theorem forever (h : Rail r i) (src : Has r i 182 (sender x y)) (k : Nat) :
    run r (136+221*k) (i+136-51*k) = nand x y := by
  have step (n : Nat) :
      Rail (run r (136+221*n)) (i+136-51*n) ∧
      Signal (run r (136+221*n)) (i+136-51*n) (nand x y) := by
    induction n with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
      exact h.advance (slow:=false) (x:=x) (y:=y) src
    | succ n ih =>
      let j : Int := i+136-51*n
      have front : Has (run r (136+221*n)) (j-272) 272 spacer := by
        have a := ih.1 0
        rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at a
        exact a
      have rem : Rail (run r (136+221*n)) (j-272) := by
        intro l
        rw [show j-272-272*l-272 = i+136-51*n-272*↑(l+1)-272 by unfold j; omega]
        exact ih.1 (l+1)
      have word := front.append (m:=width (nand x y)) (b:=state (nand x y))
        (by rw [show j-272+↑(272:Nat)=j by omega]; exact ih.2)
      rw [show 136+221*(n+1) = 136+221*n+221 by omega, run_add,
        show i+136-51*↑(n+1) = j-272+↑(span true) by simp [span,j]; omega]
      exact rem.advance (slow:=true) (x:=nand x y) (y:=false) word
  exact (step k).2.bit

end Rule30.NandLink
