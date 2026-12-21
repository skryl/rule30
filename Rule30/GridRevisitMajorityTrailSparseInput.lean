import Rule30.GridRevisitMajorityTrailSparseStream

/-!
A computable sparse raw layout, applicable to an infinite stream or to arbitrary finite words with blank exteriors. No site outside the listed pins depends on the data.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

variable {q : Clock} {f g : Data}

def input (q : Clock) (f : Data) : Row := fun j=>
  (List.range (j.toNat+1)).any fun i=>pin q i==j && f i

theorem late (q : Clock) (k : Nat) : k≤date q k := by
  induction k with
  | zero => omega
  | succ k ih => have g:=grows q k;omega

theorem injective (q : Clock) (h : pin q n=pin q k) : n=k := by
  rcases Nat.lt_trichotomy n k with l | l | l
  · have b:=before q l;omega
  · exact l
  have b:=before q l;omega

theorem high : input q f j=true ↔ ∃i,pin q i=j ∧ f i=true := by
  simp only [input,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,_,p,w⟩;exact ⟨i,p,w⟩
  rintro ⟨i,p,w⟩
  refine ⟨i,?_,p,w⟩
  have t:=late q i
  unfold pin at p;omega

theorem raw (q : Clock) (f : Data) (i : Nat) : input q f (pin q i)=f i := by
  cases v : f i
  · cases e : input q f (pin q i)
    · rfl
    obtain ⟨r,z,a⟩ := high.mp e
    rw [injective q z,v] at a;contradiction
  exact high.mpr ⟨i,rfl,v⟩

theorem blank (h : ∀i,pin q i≠j) : input q f j=false := by
  cases e : input q f j
  · rfl
  obtain ⟨r,z,_⟩ := high.mp e
  exact False.elim (h r z)

theorem prepared (q : Clock) (f : Data) (k : Nat) : Ready q (input q f) f k := by
  refine ⟨fun _ _=>raw _ _ _,?_⟩
  intro i _ j l r
  apply blank
  intro m e
  rcases Nat.lt_trichotomy m i with a | a | a
  · have t:=before q a;omega
  · rw [a] at e;omega
  by_cases w : i+1=m
  · rw [←w] at e;omega
  have t:=before q (by omega : i+1<m);omega

theorem output (q : Clock) (f : Data) (k : Nat) :
    Rule30.run (input q f) (date q k) (date q k)=parity f k := (prepared q f k).report

theorem distinct (e : ∀t,Rule30.run (input q f) t (↑t)=Rule30.run (input q g) t (↑t)) :
    f=g := by
  funext k
  cases k with
  | zero =>
    have u:=e (date q 0)
    rw [output,output] at u
    exact u
  | succ k =>
    rw [←(prepared q f (k+1)).bit,←(prepared q g (k+1)).bit,e,e]

theorem flip (q : Clock) (f : Data) (i : Nat) (b : Bool) (j : Int) :
    input q (fun k=>if k=i then b else f k) j =
      if j=pin q i then b else input q f j := by
  by_cases e : ∃k,pin q k=j
  · obtain ⟨k,rfl⟩ := e
    rw [raw,raw]
    by_cases v : k=i
    · rw [v];simp
    rw [if_neg v,if_neg (fun n=>v (injective _ n))]
  have r : ∀k,pin q k≠j := fun k n=>e ⟨k,n⟩
  rw [blank r,blank r,if_neg (Ne.symm (r i))]

def finite (w : List Bool) : Data := fun k=>w[k]?.getD false

theorem exterior (q : Clock) (w : List Bool) (j : Int)
    (l : j<0 ∨ pin q (w.length-1)<j) : input q (finite w) j=false := by
  cases v : input q (finite w) j
  · rfl
  obtain ⟨i,a,h⟩ := high.mp v
  have p:=nonnegative q i
  by_cases z : w.length≤i
  · simp [finite,List.getElem?_eq_none z] at h
  by_cases b : i=w.length-1
  · rw [←b] at l;omega
  have u:=before q (by omega : i<w.length-1);omega

end Rule30.Grid.Revisit.Majority.Trail.Sparse
