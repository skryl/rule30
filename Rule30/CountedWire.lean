import Rule30.CountedCells
import Rule30.TritArrival

/-!
Transport a loaded gate and the entire stream of future commands on
the same orbit. The interface moves right at speed one. In 60 ticks
it passes five blocks while the live word crosses two more.
-/
namespace Rule30.Counted
open Packet Watched.Control.Twelve
open Watched (Match)
set_option maxRecDepth 8000

abbrev Tape := TritLatch.Material

def blocks (n : Nat) (b : Bool) := 7*n + last b
def time (n : Nat) (b : Bool) := 60*n + delay b

structure Staged (r : Row) (j : Int) (n : Nat) (b : Bool) (x : Nat)
    (w : Nat → Fin 3) : Prop where
  tape : Tape r j w
  link : Has r j 89 bridge
  data : ∀ i : Nat, (pack (blocks n b) x).testBit i = r (j+89+i)

variable {r : Row} {j : Int} {w : Nat → Fin 3} {n x y m t z : Nat} {b q : Bool}

theorem offset (j : Int) (k : Nat) :
    trit.start j k = j - 326*((k:Int)+1) := rfl

theorem first (j : Int) : trit.start j 0 + ↑(326:Nat) = j := by
  rw [offset]
  omega

private theorem preserve (h : Tape r j w) (ht : t=60 ∨ t=72 ∨ t=84)
    (pass : Has (run r t) (trit.start j 0+t) (326+m) (trit.prepend (w 0) z)) :
    Tape (run r t) (j+t) w ∧ Has (run r t) (j+t) m z := by
  obtain ⟨near,right⟩ := Has.split (n:=326) (m:=m) (a:=trit.command (w 0)) (b:=z) pass
  rw [Int.add_right_comm,first] at right
  refine ⟨?_,right⟩
  intro k
  rw [show trit.start (j+t) k=trit.start j k+t by rw [offset,offset];omega]
  cases k with
  | zero => exact near
  | succ k =>
    have p := paired (w (k+1)) (w k)
    apply ((h.two k).after t (m:=326) (by omega)).replace (by decide)
    rcases ht with rfl|rfl|rfl
    · exact p.1
    · exact p.2.1
    · exact p.2.2

theorem matched (h : Match x y m) (k : Nat) :
    Match (pack k x) (pack k y) (12*k+m) := by
  induction k with
  | zero => simpa only [pack,Nat.mul_zero,Nat.zero_add]
  | succ k ih =>
    rw [show 12*(k+1)+m=12+(12*k+m) by omega]
    exact Cargo.throughBlock ih

theorem Staged.prefix (h : Staged r j n b x w) {k : Nat}
    (e : Match (pack k y) (pack (blocks n b) x) m) :
    Has r (trit.start j 0) (326+(89+m)) (trit.prepend (w 0) (connect k y)) := by
  have tail : Has r (j+↑(89:Nat)) m (pack k y) :=
    fun i hi => (e i hi).trans (h.data i)
  exact (h.tape 0).append (m:=89+m) (b:=connect k y) (by rw [first];exact h.link.append tail)

theorem Staged.passes (h : Staged r j (n+1) b x w) :
    Tape (run r 60) (j+60) w ∧ Has (run r 60) (j+60) 89 bridge := by
  have room : 8 ≤ blocks (n+1) b := by unfold blocks last;split <;> omega
  have a : Match (pack 8 0) (pack (blocks (n+1) b) x) 96 := by
    generalize blocks (n+1) b = d at *
    rw [show d=8+(d-8) by omega,combine]
    exact matched (m:=0) (by intro i hi;omega) 8
  exact preserve (m:=89) (z:=bridge) (t:=60) h.tape (Or.inl rfl) ((h.prefix a).checked (across _))

theorem Staged.release (h : Staged r j 0 b x w) (tag : Tag x q) :
    trit.Ready (run r (delay b)) (j+delay b) (decode b q) w := by
  have a : Match (pack (last b) (pattern q)) (pack (blocks 0 b) x) (12*last b+13) := by
    rw [show blocks 0 b=last b by simp [blocks]]
    exact matched (fun i hi => (Match.same (n:=13) tag i hi).symm) _
  have pass := (h.prefix a).checked (delivered (w 0) b q)
  rw [timed] at pass
  obtain ⟨tape,reg⟩ := preserve (m:=16) (z:=trit.state (decode b q)) h.tape
    (t:=delay b) (by cases b <;> decide) pass
  exact ⟨reg,tape⟩

/-- A right half-line read in a frame moving at speed one cannot be
affected by any cell to its left. The two rows can use different origins. -/
theorem rightward {y : Row} {a d : Int} (same : ∀ i : Nat, r (a+i)=y (d+i))
    (t i : Nat) : run r t (a+t+i) = run y t (d+t+i) := by
  induction t generalizing i with
  | zero => simpa using same i
  | succ t ih =>
    have mid (s : Int) : s+↑(t+1)+↑i=s+↑t+↑(i+1) := by omega
    have l (s : Int) : s+↑t+↑(i+1)-1=s+↑t+↑i := by omega
    have u (s : Int) : s+↑t+↑(i+1)+1=s+↑t+↑(i+2) := by omega
    rw [mid,mid d,run,run,step,step,l,l,u,u,ih,ih,ih]

theorem Staged.next (h : Staged r j (n+1) b x w) (odd : x.testBit 0=true) :
    Staged (run r 60) (j+60) n b (after x 2) w := by
  refine ⟨h.passes.1,h.passes.2,?_⟩
  intro i
  have a : ∀ z : Nat, r (j+89+z)=seed (blocks (n+1) b) x (1+↑z) := by
    intro z
    rw [seed,right,h.data]
  have e := rightward a 60 i
  rw [show blocks (n+1) b=5+blocks n b+2 by unfold blocks;omega,
    (transport odd 2 (5+blocks n b)).eq] at e
  rw [show j+60+89+↑i=j+89+↑(60:Nat)+↑i by omega,e,
    show (1:Int)+↑(60:Nat)+↑i=1+↑(12*5+i) by omega,seed,right,combine,←Nat.testBit_shiftRight,
    extract]

end Rule30.Counted
