import Rule30.Quad.GliderFetchSplit
import Rule30.CompassTriadFinite

/-! A single temporal receiver works for every address and every table.
Reading the raw initial patch once in ascending spatial order, on the
other hand, requires a distinct state after each possible Boolean table. -/
namespace Rule30.Quad.Glider.Fetch
open Branch (Block)
open Lamp.Block (total plus many)
open Threshold (low time source edge)

def query (n i : Nat) := Lamp.Block.low n i
def lo (n : Nat) := low (width n)+1
def hi (n : Nat) := source (width n)+38

theorem request (n i : Nat) (e : i≤n) :
    (query n i).length=n ∧ total (query n i) = -(i:Int) := by
  rw [query,Lamp.Block.low,plus,many,many]
  simp only [List.length_append,List.length_replicate,Tally.Op.change]
  constructor <;> omega

theorem access (n i : Nat) (v : Nat → Bool) (e : i≤n) :
    Sensor.accepts (input (query n i) (bits v)) ↔ v i=true := by
  rw [Sensor.receives,(request n i e).2]
  simp [bits,Record.value,Record.control,Tally.answer]

theorem outside (n i : Nat) (v : Nat → Bool) (e : i≤n) (k : Int) :
    (k<lo n → input (query n i) (bits v) k=Lamp.left k) ∧
    (hi n≤k → input (query n i) (bits v) k=false) := by
  have a := exteriors (query n i) (bits v) k
  rw [(request n i e).1] at a
  exact ⟨fun h => a.1 (by unfold lo at h;omega),a.2⟩

def band (x : Row) (a b : Int) : List Bool :=
  (List.range (b-a).toNat).map (fun i => x (a+↑i))

def tablePart (n : Nat) (v : Nat → Bool) :=
  band (input (query n 0) (bits v)) (lo n) (cut n)

def queryPart (n i : Nat) :=
  band (input (query n i) (bits (fun _ => false))) (cut n) (hi n)

def patch (n i : Nat) (v : Nat → Bool) :=
  band (input (query n i) (bits v)) (lo n) (hi n)

private theorem band_split (x y z : Row) (a b c : Int) (order : a<b ∧ b<c)
    (lower : ∀ k,k<b → x k=y k) (upper : ∀ k,b≤k → x k=z k) :
    band x a c=band y a b++band z b c := by
  apply List.ext_getElem
  · simp [band];omega
  intro k _ _
  unfold band
  rw [List.getElem_map,List.getElem_range]
  by_cases g : k<(b-a).toNat
  · rw [List.getElem_append_left (by simpa using g),List.getElem_map,List.getElem_range]
    exact lower _ (by omega)
  rw [List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range]
  rw [upper _ (by omega)]
  apply congrArg z
  omega

theorem split (n i : Nat) (v : Nat → Bool) (e : i≤n) :
    patch n i v=tablePart n v++queryPart n i := by
  have order : lo n<cut n ∧ cut n<hi n := by
    unfold lo low cut edge hi source time width;omega
  have len := (request n i e).1
  have zero := (request n 0 (by omega)).1
  refine band_split (input (query n i) (bits v)) (input (query n 0) (bits v))
    (input (query n i) (bits (fun _ => false))) _ _ _ order ?_ ?_
  · exact fun k g => sameTable (query n i) (query n 0) (bits v)
      (by omega) k (by rwa [len])
  exact fun k g => sameProgram (query n i) (bits v) (bits (fun _ => false)) k (by rwa [len])

theorem distinguish {S : Type} (n : Nat) (start : S) (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((patch n i v).foldl read start)=true ↔ Sensor.accepts (input (query n i) (bits v)))
    (a b : Nat) (u : a<2^(n+1)) (w : b<2^(n+1))
    (z : (tablePart n a.testBit).foldl read start=(tablePart n b.testBit).foldl read start) :
    a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i≤n
  · have result (v : Nat → Bool) :
        done ((queryPart n i).foldl read ((tablePart n v).foldl read start))=true ↔ v i=true := by
      have h := ok i e v
      rwa [split _ _ _ e,List.foldl_append,access _ _ _ e] at h
    apply Bool.eq_iff_iff.mpr
    rw [←result a.testBit,←result b.testBit,z]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+1≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u l),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w l)]

private theorem bound (n k : Nat) (f : Nat → Fin k)
    (inj : ∀ i j,i<n → j<n → f i=f j → i=j) : n≤k := by
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => (f i).val) _ _ (fun i _ => (f i).isLt)
  exact fun i j hi hj e => inj i j hi hj (Fin.ext e)

theorem states (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((patch n i v).foldl read start)=true ↔ Sensor.accepts (input (query n i) (bits v))) :
    2^(n+1)≤k := by
  exact bound (2^(n+1)) k (fun j => (tablePart n j.testBit).foldl read start)
    (distinguish n start read done ok)

theorem distinguishReverse {S : Type} (n : Nat) (start : S)
    (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((patch n i v).reverse.foldl read start)=true ↔ Sensor.accepts (input (query n i) (bits v)))
    (i j : Nat) (u : i<n+1) (w : j<n+1)
    (z : (queryPart n i).reverse.foldl read start=(queryPart n j).reverse.foldl read start) :
    i=j := by
  let v (x : Nat) := x == j
  have result (x : Nat) (e : x≤n) :
      done ((tablePart n v).reverse.foldl read ((queryPart n x).reverse.foldl read start))=true
      ↔ x=j := by
    have h := ok x e v
    rwa [split _ _ _ e,List.reverse_append,List.foldl_append,access _ _ _ e,
      show v x=(x == j) by rfl,beq_iff_eq] at h
  have a := (result j (by omega)).mpr rfl
  rw [←z] at a
  exact (result i (by omega)).mp a

theorem statesReverse (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ i≤n,∀ v : Nat → Bool,
      done ((patch n i v).reverse.foldl read start)=true ↔ Sensor.accepts (input (query n i) (bits v))) :
    n+1≤k := by
  exact bound (n+1) k (fun j => (queryPart n j).reverse.foldl read start)
    (distinguishReverse n start read done ok)

end Rule30.Quad.Glider.Fetch
