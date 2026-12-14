import Rule30.Quad.Compiler

/-!
Every state has its own signed delay. Each plus or minus acts only
on the selected state. The packet width and the nominal time are
independent of that state and of the sign. All four states survive.
-/
namespace Rule30.Quad
open Channel

abbrev Sign := Q × Bool

def effect (s : Q) (a : Sign) : Int :=
  if s=a.1 then (if a.2 then 1 else -1) else 0

def count (s : Q) : List Sign → Int
  | [] => 0
  | a::as => effect s a + count s as

/-- Four rotations implement the conditional delay. The other four
place the chosen state at zero and put it back afterwards. -/
def signed (a : Sign) : List Op :=
  List.replicate a.1.val .roll ++
    [if a.2 then .wait else .flat,.roll,if a.2 then .long else .skip,.roll] ++
    List.replicate (4-a.1.val) .roll

private theorem one : ∀ s j : Q, ∀ b : Bool,
    finish s (signed (j,b)) = s ∧
    (beats s (signed (j,b)) : Int) = 149 + effect s (j,b) ∧
    cells (signed (j,b)) = 2704 := by decide +kernel

def tally : List Sign → List Op
  | [] => []
  | a::as => signed a ++ tally as

theorem accumulated (s : Q) (as : List Sign) :
    finish s (tally as) = s ∧
    (beats s (tally as) : Int) = 149*↑as.length + count s as ∧
    cells (tally as) = 2704*as.length := by
  induction as with
  | nil => simp [tally,finish,beats,cells,tokens,span,count]
  | cons a as ih =>
    obtain ⟨f,t,c⟩ := append (signed a) (tally as) s
    have e := one s a.1 a.2
    rw [show (a.1,a.2)=a by rfl] at e
    rw [e.1] at f t
    rw [List.length_cons,tally,count,f,t,c,e.2.2,ih.1,ih.2.2]
    exact ⟨rfl,by omega,by omega⟩

def weight (as : List Sign) (f : Map) := tally as ++ compile f

theorem weighted (s : Q) (as : List Sign) (f : Map) :
    finish s (weight as f) = f s ∧
    (beats s (weight as f) : Int) = 149*↑as.length + beats 0 (compile f) + count s as ∧
    cells (weight as f) = 2704*as.length + cells (compile f) := by
  obtain ⟨a,b,c⟩ := accumulated s as
  obtain ⟨u,v,w⟩ := append (tally as) (compile f) s
  have t := uniform f s
  unfold ticks at t
  rw [a,correct] at u
  rw [a] at v
  rw [c] at w
  exact ⟨u,by unfold weight;omega,w⟩

theorem weighted_pass (s : Q) (as : List Sign) (f : Map) :
    Pass (tokens (weight as f)) (reg s) (reg (f s)) (ticks s (weight as f)) := by
  have p := pass s (weight as f)
  rwa [(weighted s as f).1] at p

end Rule30.Quad
