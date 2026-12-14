import Rule30.QuickLifetimeNand

/-!
A finite two-input transmitter starts the indefinite register.
The same detector works at every distance. The complementary
truth table initializes the first cue with the requested value at
site 8 for the event-driven NAND accumulator.
-/
namespace Rule30.Quick.Seven.Life
open Lifetime (lamp Stored event Reading)

structure Active (z : Row) (d : Nat) (r : Bool) : Prop where
  silent : ∀ t, t<d → ¬lamp.fires (run z t) ∧ ¬Cue (run z t)
  start : Stored r (run z d)
  copy : run z d 9=r

variable {z : Row} {d : Nat} {r : Bool}

theorem Active.reports (h : Active z d r) (t : Nat) :
    lamp.fires (run z t) ↔ d≤t ∧ t=d+event r ((t-d)/15) := by
  by_cases l : t<d
  · exact iff_of_false (h.silent t l).1 (by omega)
  have p := Lifetime.report h.start (t-d)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at p
  rw [p]
  omega

theorem Active.epochs (h : Active z d r) (k : Nat) :
    let u := run z (d+15*k)
    let x := Lifetime.value r k
    u 7=x ∧ u 9=x ∧ (∀ t, t<15 → Reading x (run u t) t) ∧
    run u 1 8=(!x) ∧ run u (Lifetime.slot x) 8=run u 15 7 ∧ run u 15 7=run u 15 9 := by
  dsimp only
  rw [run_add]
  have p := Lifetime.copies h.start h.copy k
  have q := Lifetime.through h.start k
  dsimp only at q
  rw [p.1] at q
  exact ⟨p.1,p.2,Lifetime.read (Lifetime.holds h.start k),q⟩

theorem Active.forever (h : Active z d r) (k : Nat) :
    lamp.fires (run z (d+event r k)) ∧ run z (d+event r k) 8=Lifetime.value r (k+1) := by
  rw [run_add]
  exact Lifetime.hit h.start k

theorem Active.edited (h : Active z d r) (k : Nat) (w : Bool) :
    let u := Lifetime.change (run z (d+15*k)) w
    Stored w u ∧ (∀ t, lamp.fires (run u t) ↔ t=event w (t/15)) ∧
    ∀ j, lamp.fires (run u (event w j)) ∧ run u (event w j) 8=Lifetime.value w (j+1) := by
  rw [run_add]
  exact Lifetime.intervene h.start k w

theorem Active.first (h : Active z d r) : NextCue z (d+moment r) ∧
    Port (run z (d+moment r)) ∧ run z (d+moment r) 8=(!r) := by
  have p := moment_bound r
  obtain ⟨a,b⟩ := begins h.start
  rw [←run_add] at a
  refine ⟨⟨by omega,(marked a).1,?_⟩,⟨_,a⟩,(marked a).2⟩
  intro t _ l
  by_cases y : t<d
  · exact (h.silent t y).2
  rw [show t=d+(t-d) by omega,run_add]
  exact b _ (by omega)

def tick0 (n : Nat) := 4266+70*n
def complement (g : Fin 16) : Fin 16 := ⟨15-g.val,by omega⟩
def sourceCode (n : Nat) (g : Fin 16) := code n (complement g)
def atCue (n : Nat) (x : Bool) := tick0 n+moment (!x)

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem implements :
    Active ((code n g).row (a::b::w)) (tick0 n) (Program.value g a b) := by
  rw [encoded,show tick0 n=date n by unfold tick0 date Jump.time;omega]
  exact ⟨quiet _ _ _ _ _,(ready _ _ _ _ _).1,(ready _ _ _ _ _).2⟩

theorem load :
    let z := (sourceCode n g).row (a::b::w)
    let x := Program.value g a b
    NextCue z (atCue n x) ∧ Port (run z (atCue n x)) ∧ run z (atCue n x) 8=x := by
  have p := (implements n (complement g) a b w).first
  have q := (show ∀ g : Fin 16, ∀ a b : Bool,
      Program.value (complement g) a b=(!Program.value g a b) by decide +kernel) g a b
  rw [q,Bool.not_not] at p
  exact p

theorem circuit (f : Policy) (k : Nat) :
    let z := (sourceCode n g).row (a::b::w)
    let x := Program.value g a b
    let u := run z (atCue n x)
    let p := visit f u k
    let y := accumulator f x k
    let c := f k y
    let t := latency y c
    Cue p ∧ p 8=y ∧ NextCue (write p c) t ∧
    visit f u (k+1)=run (write p c) t ∧ run (write p c) t 8=Quick.nand y c := by
  obtain ⟨_,p,e⟩ := load n g a b w
  have q := scanned p f k
  rw [e] at q
  dsimp only
  refine ⟨(identified q.1).1,q.2,?_⟩
  rw [←q.2]
  exact ⟨(gate q.1 _).1,rfl,(gate q.1 _).2.2⟩

theorem autonomous (k : Nat) :
    let z := (sourceCode n g).row (a::b::w)
    let x := Program.value g a b
    let u := run z (atCue n x+timeAt idle x k)
    let y := accumulator idle x k
    Cue u ∧ u 8=y ∧ NextCue u (latency y y) ∧ run u (latency y y) 8=(!y) := by
  obtain ⟨_,p,e⟩ := load n g a b w
  have q := scanned p idle k
  rw [unedited p,e,←run_add] at q
  dsimp only
  refine ⟨(identified q.1).1,q.2,?_⟩
  rw [←q.2]
  exact ⟨(natural q.1).1,(natural q.1).2.2⟩

end Rule30.Quick.Seven.Life
