import Rule30.FetchCases

/-!
An exact lifetime for one selected change. The difference persists
through arbitrarily many equal pairs of arbitrary values. The first
unequal pair merges the selectors. Regardless of this distinction
the two runs use identical later stored values and copies.
-/
namespace Rule30.Fetch
open Diagonal.Packets.Ground (right)

theorem apart (p : Tape) (s t : Bool) (k : Nat) :
    eval s p k≠eval t p k ↔ s≠t ∧ ∀ i<k,(p i).1=(p i).2 := by
  have e (a b : Bool) (d : Pair) :
      pick d a≠pick d b ↔ a≠b ∧ d.1=d.2 := by
    rcases d with ⟨x,y⟩
    cases a <;> cases b <;> cases x <;> cases y <;> decide
  induction k with
  | zero =>
    change s≠t ↔ _
    simp
  | succ k ih =>
    rw [eval_step,eval_step,e,propext ih]
    constructor
    · rintro ⟨⟨z,f⟩,h⟩
      refine ⟨z,?_⟩
      intro i hi
      by_cases eq : i=k
      · rw [eq];exact h
      exact f i (by omega)
    rintro ⟨z,f⟩
    exact ⟨⟨z,fun i hi => f i (by omega)⟩,f k (by omega)⟩

def after (k : Nat) := 147+312*k
def line (j : Int) (k : Nat) := j-297-458*(k:Int)

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem later (h : Ready r j s p) (x y : Bool) (k : Nat) :
    Step (write r j x y) (after k) (line j k)
      (eval (pick (x,y) s) (skip p 1) k) (p (k+1)) := by
  have a := (choose_new h x y).run valid k
  rw [show reader.position (j-146) k=line j k+4+↑(after k) by
    change j-146+↑k*((312:Int)-458)=line j k+4+↑(after k)
    unfold line after;omega,
    show reader.ticks=312 by rfl,← run_add] at a
  simpa only [Nat.zero_add] using effect (j:=line j k) (t:=after k) a

theorem command_lifetime (h : Ready r j s p) (x y u v : Bool) (k : Nat) :
    let t := after k
    let i := line j k
    let a := write r j x y
    let b := write r j u v
    right a (t+129) (i-199)=right b (t+129) (i-199) ∧
    right a (t+165) (i-234)=right b (t+165) (i-234) ∧
    (right a (t+138) (i-199)≠right b (t+138) (i-199) ↔
      pick (x,y) s≠pick (u,v) s ∧ ∀ l<k,(p (l+1)).1=(p (l+1)).2) := by
  have a := later h x y k
  have b := later h u v k
  have e (c d z : Bool) : command c z≠command d z ↔ c≠d := by decide +revert
  dsimp only
  rw [a.storedB,b.storedB,a.copied,b.copied,a.xor,b.xor,e,apart]
  exact ⟨rfl,rfl,Iff.rfl⟩

def equalPairs (d : Nat → Bool) : Tape := fun i => (d i,d i)

theorem unbounded {d : Nat → Bool} (h : Ready r j s (equalPairs d))
    (x y : Bool) (k : Nat) :
    let t := after k
    let i := line j k
    let a := write r j x y
    let b := write r j (x ^^ s) (y ^^ (!s))
    right a (t+129) (i-199)=right b (t+129) (i-199) ∧
    right a (t+165) (i-234)=right b (t+165) (i-234) ∧
    right a (t+138) (i-199)≠right b (t+138) (i-199) := by
  obtain ⟨a,b,c⟩ := command_lifetime h x y (x ^^ s) (y ^^ (!s)) k
  apply And.intro a
  apply And.intro b
  exact c.mpr ⟨by cases s <;> cases x <;> cases y <;> decide,fun _ _ => rfl⟩

end Rule30.Fetch
