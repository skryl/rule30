import Rule30.TwoReachDwellTail

/-!
Once the finitely many non-rotation commands are past, the answer
stabilizes along a straight ray. The ray has fixed period and slope
for every table and pair of operands. This is an eventual-value
observer, not a first-hit detector at arbitrary intermediate times.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (State Table)
open Barrington.Uniform (values)
open Feedback.Five (eval packet compose)
open Feedback.Five.Serial (Input words)
variable {m : Nat} {p : Table m} {s : State m} {a : Nat}

def view (x : Row) (k : Nat) := run x (195*k) (5-90*(k:Int))

theorem tail_state {f : Input} {n k : Nat} (h : Silent f n) (l : n≤k)
    (u : n%5=0) (v : k%5=0) (z : Feedback.Five.State) :
    eval (words f k) z=eval (words f n) z := by
  have d : Dense.drop f n=fun _ => false := funext fun i => h _ (by omega)
  have eq := Dense.words_join f n (k-n)
  rw [show n+(k-n)=k by omega,d] at eq
  rw [eq,compose]
  have b : words (fun _ => false) (k-n)=List.replicate (k-n) false := by
    rw [words,List.map_const',List.length_range]
  rw [b,rotate _ _ (by omega)]

theorem frozen (h : Silent (feed p s) (Flow.count stages a)) {k : Nat}
    (l : Flow.count stages a≤k) (v : k%5=0) :
    run (row p s) (39*k) (5-18*(k:Int))=run (row p s) (tick a) (site a) := by
  have left := Dense.bit (feed p s) 4 k 5 (by decide)
  rw [tail_state h l (multiple a) v] at left
  exact left.trans (Dense.bit (feed p s) 4 (Flow.count stages a) 5 (by decide)).symm

theorem decided (h : Silent (feed p s) (Flow.count stages a)) :
    Halts (step p) (stopped p) s ↔ run (row p s) (tick a) (site a)=false := by
  constructor
  · rintro ⟨i,e⟩
    let t := Global.release m i+Flow.count stages a
    have c := Flow.bound stages t
    rw [← frozen h (show Flow.count stages a≤Flow.count stages t by unfold t at *;omega)
      (multiple t)]
    exact (sample p s t).mpr ⟨i,by unfold t;omega,e⟩
  intro g
  exact (halts p s).mpr ⟨a,g⟩

theorem fixed_ray (s : State m) :
    ∃ u, ∀ p : Table m, ∀ k, u≤k →
      (view (row p s) k=false ↔ Halts (step p) (stopped p) s) := by
  obtain ⟨a,h⟩ := eventual s
  refine ⟨Flow.count stages a,?_⟩
  intro p k l
  have g := frozen (h p) (k:=5*k) (by omega) (by omega)
  rw [view,show 195*k=39*(5*k) by omega,show 5-90*(k:Int)=5-18*↑(5*k:Nat) by omega,
    g,decided (h p)]

theorem limit_iff (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ u, ∀ k, u≤k → view (row p s) k=false := by
  obtain ⟨u,g⟩ := fixed_ray s
  constructor
  · exact fun h => ⟨u,fun k l => (g p k l).mpr h⟩
  rintro ⟨v,h⟩
  exact (g p (u+v) (by omega)).mp (h _ (by omega))

/-- Common finite width and settling time for each entry/operand triple.
Both bounds may be ineffective. -/
theorem finite_limit (s : State m) :
    ∃ r u, ∀ p : Table m, (patch p s r).row []=row p s ∧
      ∀ k, u≤k → (view ((patch p s r).row []) k=false ↔ Halts (step p) (stopped p) s) := by
  obtain ⟨u,g⟩ := fixed_ray s
  obtain ⟨r,h⟩ := supported s
  exact ⟨r,u,fun p => ⟨fits (h p),by rw [fits (h p)];exact g p⟩⟩

end Rule30.Two.Reach.First.Resident
