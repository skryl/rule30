import Rule30.Quad.GliderLampLayout
import Rule30.CompassTriadFinite

/-! Even a classifier chosen separately for each slot count requires
at least n+1 states on the raw initial patches with two n-slot inputs.
No condition is imposed on a negative final count. -/
namespace Rule30.Quad.Glider.Lamp.Block

def band (x : Row) (top stop : Int) : List Bool :=
  (List.range (top-stop).toNat).map (fun i => x (top-1-↑i))

def upper (n : Nat) := entry (2*n)+42
def lower (n : Nat) := Lamp.low (duration (2*n))+1
def mid (n : Nat) := boundary (2*n) n

theorem order (n : Nat) : lower n<mid n ∧ mid n<upper n := by
  unfold lower mid upper boundary entry port Lamp.low handover
  omega

def patch (n a b : Nat) :=
  let x := input (word n a b)
  band x (upper n) (mid n) ++ band x (mid n) (lower n)

theorem size (n a b : Nat) : (patch n a b).length=(upper n-lower n).toNat := by
  have h := order n
  simp [patch,band]
  omega

theorem patch_bit (n a b i : Nat) (h : i<(patch n a b).length) :
    (patch n a b)[i]=input (word n a b) (upper n-1-↑i) := by
  have v := order n
  unfold patch band at *
  by_cases e : i<(upper n-mid n).toNat
  · rw [List.getElem_append_left (by simpa using e),List.getElem_map,List.getElem_range]
  rw [List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range]
  apply congrArg (input (word n a b))
  omega

theorem exteriors (n a b : Nat) (u : a≤n) (v : b≤a) (k : Int) :
    (k<lower n → input (word n a b) k=Lamp.left k) ∧
    (upper n≤k → input (word n a b) k=false) := by
  have h : Branch.valid false (program (word n a b)) :=
    ⟨(by change 0≤Branch.score _ _;rw [amount];omega),True.intro⟩
  have g := tails h k
  rw [(width _).1,(width _).2,(lengths n a b u (by omega)).2.2] at g
  exact ⟨fun c => g.1 (by unfold lower at c;omega),g.2⟩

def firstHalf (n a : Nat) := band (input (word n a 0)) (upper n) (mid n)
def lastHalf (n b : Nat) := band (input (word n 0 b)) (mid n) (lower n)

private theorem joinEq {a b c d : List Bool} (h : a=c) (e : b=d) : a++b=c++d := by rw [h,e]

theorem independent (n a b : Nat) (u : a≤n) (v : b≤n) :
    patch n a b=firstHalf n a++lastHalf n b := by
  unfold patch firstHalf lastHalf band
  dsimp only
  apply joinEq
  · apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at h
    rw [separation _ _ _ u v,if_pos (by unfold mid at h;omega)]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map,List.getElem_range]
  rw [separation _ _ _ u v,if_neg (by unfold mid;omega)]

theorem distinguish {S : Type} (n : Nat) (start : S) (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ a b,a≤n → b≤a →
      (done ((patch n a b).foldl read start)=true ↔
        FastReturn.alarm.eventually (input (word n a b))))
    (i j : Nat) (hi : i≤n) (hj : j≤n)
    (e : (firstHalf n i).foldl read start=(firstHalf n j).foldl read start) : i=j := by
  have sep (a b : Nat) (u : a≤n) (v : b≤a) :
      done ((lastHalf n b).foldl read ((firstHalf n a).foldl read start))=true ↔ a=b := by
    have g := ok a b u v
    rwa [independent n a b u (by omega),List.foldl_append,equal n a b v] at g
  rcases Nat.le_total i j with g|g
  · have t := (sep i i hi (Nat.le_refl _)).mpr rfl
    rw [e] at t
    exact ((sep j i hj g).mp t).symm
  have t := (sep j j hj (Nat.le_refl _)).mpr rfl
  rw [←e] at t
  exact (sep i j hi g).mp t

theorem states (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ a b,a≤n → b≤a →
      (done ((patch n a b).foldl read start)=true ↔
        FastReturn.alarm.eventually (input (word n a b)))) : n+1≤k := by
  let f (i : Nat) := (firstHalf n i).foldl read start
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => (f i).val) _ _ (fun i _ => (f i).isLt)
  exact fun i j hi hj e => distinguish n start read done ok i j (by omega) (by omega) (Fin.ext e)

theorem nonregular (k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ n a b,a≤n → b≤a →
      (done ((patch n a b).foldl read start)=true ↔
        FastReturn.alarm.eventually (input (word n a b)))) : False := by
  have h := states k k start read done (ok k)
  omega

end Rule30.Quad.Glider.Lamp.Block
