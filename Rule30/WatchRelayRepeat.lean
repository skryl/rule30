import Rule30.WatchRelayCycle

/-!
Every block of the cyclic program is revisited on the same orbit.
The accumulator and the command are physical inputs to the count
test, whose result becomes the next accumulator. Time advances by
the duration of the program and the frame moves left by its width.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Cycle

open Store FeedRail

def iterate (ss : List Stage) (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => finalWord ss (iterate ss w n)

def value (ss : List Stage) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => evaluate ss (value ss b n)

def tickAt (ss : List Stage) (n : Nat) := n*cost ss
def gone (ss : List Stage) (n : Nat) := n*length ss

variable {w : Nat} {b : Bool}

theorem again (h : Held w b) (ss : List Stage) (n : Nat) :
    Held (iterate ss w n) (value ss b n) ∧
    shift (gone ss n) (run (source ss w) (tickAt ss n))=source ss (iterate ss w n) := by
  induction n with
  | zero => simp [gone,tickAt,shift_zero,run,iterate,value,h]
  | succ n ih =>
    have a := restore ih.1 ss
    rw [gone,tickAt] at ih
    rw [gone,tickAt,Nat.succ_mul,Nat.succ_mul,shifts,run_add,←moved,ih.2]
    exact a

theorem entered (h : Held w b) (ss : List Stage) (n : Nat) :
    shift (gone ss (n+1)) (run (source ss w) (tickAt ss n))=
      start ss (loop ss) (iterate ss w n) := by
  have a := (again h ss n).2
  rw [gone] at a
  rw [gone,Nat.succ_mul,shifts,a,start,close]
  rfl

theorem registers (h : Held w b) (xs ys : List Stage) (s : Stage) (n : Nat) :
    let ss := xs++s::ys
    let z := source ss w
    let t := tickAt ss n+cost xs
    let d : Int := ↑(length ys)-↑(gone ss (n+1))
    let x := d+↑s.width
    let u := run z t
    let v := run z (t+s.cut)
    let y := run z (t+s.duration)
    u x=(!s.bit) ∧ u (x+1)=false ∧ u (x+2)=evaluate xs (value ss b n) ∧
    v (d+3)=(u (x+2) && !u x) ∧ v (d+5)=(!v (d+3)) ∧ y (d+2)=v (d+5) := by
  let ss := xs++s::ys
  have a := ports (again h ss n).1 xs ys s (loop ss)
  dsimp only at a ⊢
  rw [←entered h ss n] at a
  simp only [moved,shift,←run_add] at a
  simpa only [Int.add_assoc,show ∀ i j k : Int,i-j+k=i+k-j by intros;omega,ss,Nat.add_assoc] using a

theorem entry (h : Held w b) (ss : List Stage) (n : Nat) :
    run (source ss w) (tickAt ss n) (2-↑(gone ss n))=value ss b n := by
  obtain ⟨u,e⟩ := again h ss n
  change shift (gone ss n) (run (source ss w) (tickAt ss n)) 2=_
  rw [e]
  change (iterate ss w n <<< 1).testBit 1=_
  simpa [Nat.testBit_shiftLeft] using u.value

theorem front (h : Held w b) (s : Stage) (n : Nat) :
    let z := source [s] w
    let t := n*s.duration
    let i : Int := -↑(n*s.width)
    let j : Int := i-↑s.width
    let u := run z t
    let y := run z (t+s.cut)
    let v := run z (t+s.duration)
    u i=(!s.bit) ∧ u (i+2)=value [s] b n ∧
    y (j+3)=(u (i+2) && !u i) ∧ y (j+5)=(!y (j+3)) ∧ v (j+2)=y (j+5) := by
  have a := registers h [] [] s n
  dsimp only at a ⊢
  have e : (0:Int)-↑((n+1)*s.width) = -↑(n*s.width)-↑s.width := by rw [Nat.succ_mul];omega
  simp only [List.nil_append,gone,length,cost,Nat.add_zero,tickAt,evaluate,
    show (↑(0:Nat):Int)=0 from rfl,e,Int.sub_add_cancel] at a
  exact ⟨a.1,a.2.2⟩

theorem alternates (m : Nat) (q : Bool) (n : Nat) :
    value [Flip.stage m] q (n+1)=(!value [Flip.stage m] q n) := by
  rw [value,evaluate,evaluate]
  simp [Stage.compute,Flip.stage]

theorem rising (h : Held w b) (m n : Nat) :
    let s := Flip.stage m
    let z := source [s] w
    let t := n*s.duration
    let x : Int := 2-↑(n*s.width)
    run z (t+s.duration) (x-↑s.width)=(!run z t x) := by
  have a := entry h [Flip.stage m] (n+1)
  rw [alternates,←entry h] at a
  simpa only [tickAt,cost,gone,length,Nat.add_zero,Nat.succ_mul,Int.natCast_add,
    show ∀ i j k : Int,i-(j+k)=i-j-k by intros;omega] using a


theorem counts (h : Held w b) (m n : Nat) :
    let s := Flip.stage m
    let z := run (source [s] w) (n*s.duration+s.cut)
    let y := shift ((n+1)*s.width) z
    if value [s] b n then ∃ x, ∀ i : Nat, y (1+↑i)=(pack 2 x).testBit i
    else Depth y 0 := by
  let s := Flip.stage m
  let x := iterate [s] w n
  have a := (again h [s] n).1
  have e := entered h [s] n
  rw [start_cons,compile,length,shift_zero] at e
  simp only [tickAt,gone,cost,length,Nat.add_zero] at e
  have g := physical (received a true m)
  dsimp only
  rw [run_add,←moved,e,(s.split (loop [s]) x).eq]
  cases v : value [s] b n
  · rw [v] at g
    simp only [Bool.false_eq_true,if_false] at g ⊢
    exact ⟨s.middle x,g.2.2,Control.right _ _⟩
  rw [v] at g
  simp only [if_true] at g ⊢
  obtain ⟨u,t⟩ := g.2.2
  rw [show s.middle x=pack 2 u from t]
  exact ⟨u,Control.right _ _⟩

end Rule30.Watched.Control.Fifteen.Relay.Cycle
