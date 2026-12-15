import Rule30.TwoReachDwellMachine

/-!
Uniform finite support for fixed entry and operands, independently of
the program table. This section proves existence of a finite exterior
radius. No algorithm selecting such a radius is used in the row.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (State Table)
open Feedback.Five
open Feedback.Five.Serial (Input words)
variable {m : Nat}

/-- The reference is exactly periodic outside the last 873 cells. -/
def Exterior (x : Row) (r : Nat) := ∀ i : Int, i < -(r:Int) → x i = Dwell.profile i

def Silent (f : Input) (n : Nat) := ∀ k, n≤k → f k=false

def trim (f : Input) (n : Nat) : Input := fun k => if k<n then f k else false

theorem trimmed (f : Input) (n : Nat) : Silent (trim f n) n := by
  intro k h
  exact if_neg (Nat.not_lt.mpr h)

theorem silent_tail {f : Input} {n : Nat} (h : Silent f n) :
    Exterior (Dense.row f 4) (939+633*n) := by
  have z : Dense.drop f n=(fun _ => false) := funext fun k => h (n+k) (by omega)
  have eq (i : Int) (hi : i<0) : Dense.tape (Dense.drop f n) i=Dwell.profile i := by
    rw [z,Dense.tape,words,List.map_const']
    exact Dwell.hold _ i hi
  intro i hi
  rw [Dense.row,if_pos (by omega),Dense.load_eq f n i (by omega)]
  have f0 : Routing.Op.Pins (Dense.tape (Dense.drop f n)) (-i).toNat Dwell.profile :=
    fun j _ hj => eq j hj
  rw [Dwell.preserve (words f n) f0 i (by omega) (by omega)]
  exact Dwell.tail (words f n) i (by rw [Dense.words_length];omega)

theorem same_band {f g : Input} {n : Nat} (h : ∀ k, k<n → f k=g k)
    (i : Int) (lo : -57*(n:Int)≤i) : Dense.row f 4 i=Dense.row g 4 i := by
  by_cases u : i<0
  · have eq : words f n=words g n :=
      List.map_congr_left (fun j e => h j (List.mem_range.mp e))
    rw [Dense.row,Dense.row,if_pos u,if_pos u,
      Dense.initial f n Dwell.profile i (by omega) u,
      Dense.initial g n Dwell.profile i (by omega) u,eq]
  rw [Dense.row,Dense.row,if_neg u,if_neg u]

theorem supported (s : Ray.State m) : ∃ r, ∀ p : Table m, Exterior (row p s) r := by
  obtain ⟨a,h⟩ := eventual s
  exact ⟨939+633*Flow.count stages a,fun p => silent_tail (h p)⟩

/-- Move the seam to a common phase of the 12238-period. -/
def reach (r : Nat) := 180+12238*(r/12238+1)

def patch (p : Table m) (s : Ray.State m) (r : Nat) : Encoding :=
  Feedback.patch Feedback.period (fun _ => -↑(reach r)) (fun _ => reach r+8)
    (fun _ => row p s)

theorem fits {p : Table m} {s : Ray.State m} {r : Nat} (h : Exterior (row p s) r) :
    (patch p s r).row []=row p s := by
  apply Feedback.patched
  · intro i hi
    change i < -↑(reach r) at hi
    have e : r≤reach r := by unfold reach;omega
    rw [h i (by omega),Dwell.profile,if_pos (by unfold reach at hi;omega),
      Recurrent.ground,if_pos (by unfold reach at hi;omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,reach]
    congr 1
    unfold reach at hi
    omega
  intro i hi
  change -↑(reach r)+↑(reach r+8:Nat)≤i at hi
  rw [row,Dense.row,if_neg (by omega),if_neg (by omega)]

/-- An existential finite row, with common width for all program tables.
The quantifier over r is essential. -/
theorem finite_patch (s : Ray.State m) :
    ∃ r, ∀ p : Table m, (patch p s r).row []=row p s ∧
      ((patch p s r).data []).length=reach r+8 := by
  obtain ⟨r,h⟩ := supported s
  exact ⟨r,fun p => ⟨fits (h p),by simp only [patch,Feedback.patch,List.length_ofFn]⟩⟩

end Rule30.Two.Reach.First.Resident
