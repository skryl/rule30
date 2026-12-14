import Rule30.WatchDuetRead

/-!
Each nontrivial script can repeat on one orbit. Both registers are
read at every transition of every round. The periodic tails can be
chosen once for the script, independently of the input.
-/
namespace Rule30.Watched.Control.Motion.Duet

open FeedRail

def forever (fs : List Map) (x : Nat) := Loop.source (text fs) x
def advanceWord (fs : List Map) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => result (text fs) (advanceWord fs x n)
def state (fs : List Map) (i : State) : Nat → State
  | 0 => i
  | n+1 => compute fs (state fs i n)
def rounds (fs : List Map) (n : Nat) := n*duration fs
def offset (fs : List Map) (n : Nat) := n*travel fs

variable {fs : List Map} {x : Nat} {i : State}

theorem fixed (pos : 0<travel fs) :
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤duration fs+travel fs+2^(2*duration fs) ∧
      ∀ (x : Code Nat) (w : List Bool),
        (Loop.code (text fs) a p gt x).row w=forever fs (x w) :=
  Loop.fixed pos (lengths fs).2.1 (run_ok (valid 0 0) fs).1

theorem again (pos : 0<travel fs) (h : Holds x i) (n : Nat) :
    Holds (advanceWord fs x n) (state fs i n) ∧
    shift (offset fs n) (run (forever fs x) (rounds fs n))=forever fs (advanceWord fs x n) := by
  induction n with
  | zero => simp [offset,rounds,shift_zero,run,advanceWord,state,h]
  | succ n ih =>
    obtain ⟨a,b⟩ := run_ok ih.1 fs
    rw [offset,rounds] at ih
    rw [offset,rounds,Nat.succ_mul,Nat.succ_mul,shifts,run_add,←moved,ih.2]
    exact ⟨b,Loop.restore pos a⟩

theorem cells (pos : 0<travel fs) (h : Holds x i) (n : Nat) :
    let z := run (forever fs x) (rounds fs n)
    z (4-↑(offset fs n))=first (state fs i n) ∧
      z (36-↑(offset fs n))=second (state fs i n) := by
  obtain ⟨u,e⟩ := again pos h n
  have a := entry u (Loop.loop (text fs))
  simp only [forever,Loop.source] at e
  rw [←e] at a
  exact a

theorem entered (pos : 0<travel fs) (h : Holds x i) (n : Nat) :
    shift (offset fs (n+1)) (run (forever fs x) (rounds fs n))=
      start (text fs) (Loop.loop (text fs)) (advanceWord fs x n) := by
  have a := (again pos h n).2
  rw [offset] at a
  rw [offset,Nat.succ_mul,shifts,a,start,Loop.close pos]
  rfl

theorem checkpoint (f g : List Map) (pos : 0<travel (f++g)) (h : Holds x i) (n : Nat) :
    let fs := f++g
    let z := run (forever fs x) (rounds fs n+duration f)
    let j : Int := ↑(travel g)-↑(offset fs (n+1))
    let a := compute f (state fs i n)
    z (j+4)=first a ∧ z (j+36)=second a := by
  have v := visits (again pos h n).1 f g (Loop.loop (text (f++g)))
  dsimp only at v ⊢
  rw [←entered pos h n] at v
  simp only [moved,shift,←run_add] at v
  simpa only [show ∀ i j k : Int,i-j+k=i+k-j by intros;omega] using v

def carry : Map := perm 1 3 0 2

theorem carry_bits (i : State) : first (carry i)=(!second i) ∧ second (carry i)=first i :=
  (show ∀ j : State, first (carry j)=(!second j) ∧ second (carry j)=first j by decide) i

theorem carry_word : program [carry]=[.turn,.cycle,.cycle] := by decide +kernel

theorem carry_size : travel [carry]=276 ∧ duration [carry]=790 := by
  unfold travel duration text
  rw [carry_word]
  decide +kernel

theorem feedback (h : Holds x i) (n : Nat) :
    let z := forever [carry] x
    let t := n*790
    let j : Int := -↑(n*276)
    let a := run z t
    let b := run z (t+790)
    b (j+4-276)=(!a (j+36)) ∧ b (j+36-276)=a (j+4) := by
  have p : 0<travel [carry] := by rw [carry_size.1];decide
  have a := cells p h n
  have b := cells p h (n+1)
  simp only [rounds,offset,carry_size.1,carry_size.2,Nat.succ_mul,state,compute] at a b
  dsimp only
  rw [show ∀ i : Int, -↑(n*276:Nat)+i-276=i-↑(n*276+276:Nat) by intros;omega,
      show ∀ i : Int, -↑(n*276:Nat)+i-276=i-↑(n*276+276:Nat) by intros;omega,
      show ∀ i : Int, -↑(n*276:Nat)+i=i-↑(n*276:Nat) by intros;omega,
      show ∀ i : Int, -↑(n*276:Nat)+i=i-↑(n*276:Nat) by intros;omega,
      a.1,a.2,b.1,b.2]
  exact carry_bits _

end Rule30.Watched.Control.Motion.Duet
