import Rule30.TransitSpoolLookup

/-!
A fixed pair repeatedly selects and reads one of two remote literal
cells. Any finite sequence of addresses has a program. Complementing
the initial selector exchanges the choices in all reads, without
modifying the program or any other cell.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)
open StripBits (number small label)

def commands (n : Nat) (v : Nat → Bool) :=
  number (fun i => v i ^^ v (i+1)) n

def install (n d : Nat) (v : Nat → Bool) (a p q : Bool) :=
  (table (2*d+10) n).seed (commands n v) true a (storage d p q)

theorem address (v : Nat → Bool) {i n : Nat} (l : i≤n) :
    total (commands n v) i=(v 0 ^^ v i) := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [total,ih (by omega),commands,label _ _ _ l]
    simp [Bool.xor_assoc]

theorem literal (n d : Nat) (v : Nat → Bool) (a p q : Bool) :
    let x := install n d v a p q
    x (-2)=a ∧ x (spot d+1)=p ∧ x (spot d+4)=q := by
  have r := (table (2*d+10) n).records (d:=d) (by omega) (commands n v) a p q
  exact ⟨rfl,r.2.2⟩

theorem disjoint (n d : Nat) (v : Nat → Bool) (a b p q : Bool)
    (j : Int) (e : j≠ -2) :
    install n d v a p q j=install n d v b p q j := by simp [install,Table.seed,e]

variable {i n d : Nat}

/-- One finite actuator for either initial selector and all four
choices of the two remote records. Every indicated pass is on
the original orbit. The complete wire and both records reset. -/
theorem recurring (l : 0<d) (m : 256∣d) (b : i<n)
    (v : Nat → Bool) (a p q : Bool) (r : Nat) :
    let s := table (2*d+10) n
    let x := install n d v a p q
    let u := period s.width (2*d+10)*r
    let t := u+s.tick i
    let choice := a ^^ (v 0 ^^ v i)
    (s.marker (commands n v) i).fires (frame x t) ∧
    t+d+5<u+s.tick (i+1) ∧ frame x t (-2)=choice ∧
    frame x (t+d) (wire d)=choice ∧
    frame x (t+d+5) (spot d)=(if choice then q else p) ∧
    Clear (frame x (u+s.tick (i+1))) d ∧
    Record (frame x (u+s.tick (i+1))) d p q := by
  let k := 2*d+10
  let s := table k n
  let x := install n d v a p q
  let u := period s.width k*r
  let w := commands n v
  have h : s.Ready w 0 x := s.installed w true a _
  have z : Blank x s.width := by simpa only [Ruler.origin] using s.input h 0
  have e (j : Int) (g : -2-↑k≤j) : frame x u j=x j := by
    simpa only [Nat.add_zero,Ruler.origin] using z.repeat k 0 r j g
  have setup : s.Ready w 0 (frame x u) :=
    fun j g => (e _ (by omega)).trans (h j g)
  have init : Clear x d ∧ Record x d p q :=
    let q' := s.records (d:=d) (by unfold k;omega) w a p q
    ⟨q'.1,q'.2.1⟩
  have g : Clear (frame x u) d :=
    fun j lo hi => (e _ (by unfold k;unfold wire at lo;omega)).trans (init.1 j lo hi)
  have f : Record (frame x u) d p q :=
    fun j lo => (e _ (by unfold k spot wire;omega)).trans (init.2 j lo)
  have a' : frame x u (-1)=true := e _ (by omega)
  have t := s.lookup setup (show w<2^n from small ..) a' g f l m
    (show 2*d+10≤k by exact Nat.le_refl _) b
  dsimp only at t
  have old : frame x u (-2)=a := e _ (by omega)
  rw [old,address v (Nat.le_of_lt b)] at t
  refine ⟨s.recurring h (Nat.le_of_lt b) r,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.add_assoc,Nat.add_assoc]; exact Nat.add_lt_add_left t.1 u
  · rw [Ruler.add];exact t.2.1
  · rw [Nat.add_assoc,Ruler.add];exact t.2.2.1
  · rw [Nat.add_assoc,Nat.add_assoc,Ruler.add];exact t.2.2.2.2.1
  · rw [Ruler.add];exact t.2.2.2.2.2.1
  · rw [Ruler.add];exact t.2.2.2.2.2.2

end Rule30.Transit.Spool
