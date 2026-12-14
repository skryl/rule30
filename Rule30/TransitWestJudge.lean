import Rule30.TransitWestLatch

/-!
Compile the earliest differing symbol into a common receiver. After
one optional inversion, use idle instructions until the requested tick.
The outputs remain opposite at every subsequent tick.
-/
namespace Rule30.Transit.West
open Carrier (ray Agree background)
open Ruler (frame)
open Commands (Op)

def mismatch (x y : Row) (d : Int) (t : Nat) := decide (trace x d t ≠ trace y d t)

def index (x y : Row) (d : Int) (T : Nat) :=
  Odometer.first (mismatch x y d) (T-1)

def side (x y : Row) (d : Int) (n : Nat) := decide (frame x n d=frame y n d)

def idle (i : Nat) : List Op := List.replicate i (false,false)

def start (x y : Row) (d : Int) (T : Nat) :=
  let n := index x y d T
  address 1 n (side x y d n)

def judge (x y : Row) (d : Int) (T : Nat) :=
  let n := index x y d T
  let far := side x y d n
  receiver x d n far (read x d n far) (idle (T-n-1))

structure First (x y : Row) (d : Int) (n : Nat) : Prop where
  prior : Common x y d n
  ne : trace x d n ≠ trace y d n

variable {x y z data : Row} {d : Int} {n t T : Nat} {far b : Bool}

theorem found (h : ∃ t, t<T ∧ trace x d t ≠ trace y d t) :
    index x y d T<T ∧ First x y d (index x y d T) := by
  obtain ⟨t,lt,ne⟩ := h
  obtain ⟨le,low,last⟩ := Odometer.first_spec (mismatch x y d) (T-1)
  change index x y d T≤T-1 at le
  have eq (k : Nat) (l : k<index x y d T) : trace x d k=trace y d k := by
    simpa [mismatch,Odometer.blank] using low k l
  refine ⟨by omega,eq,?_⟩
  intro same
  have e : index x y d T=T-1 := last (by
    change mismatch x y d (index x y d T)=false
    simp [mismatch,same])
  apply ne
  by_cases before : t<index x y d T
  · exact eq t before
  rwa [show t=index x y d T by omega]

theorem First.site (h : First x y d n) :
    Admitted x d n (side x y d n) ∧ Admitted y d n (side x y d n) ∧
    read x d n (side x y d n) ≠ read y d n (side x y d n) := by
  obtain ⟨f,hx,hy,e⟩ := choice h.ne
  have eq : side x y d n=f := by
    cases f
    · simp [side,show frame x n d≠frame y n d from e]
    simp [side,hx rfl,hy rfl]
  rw [eq]
  exact ⟨hx,hy,e⟩

theorem idle_run (i : Nat) (w : Bool) : Commands.execute (idle i) w=w := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [idle,List.replicate_succ]
    exact (show Commands.execute (idle i) (Commands.act (false,false) w) = w by
      rw [ih];cases w <;> rfl)

structure Stored (z : Row) (T : Nat) (b : Bool) : Prop where
  aligned : Agree 0 (ray z T) (ray background T)
  result : ray z T 1=b

theorem store (h : Common x data d n) (ok : Admitted data d n far) (lt : n<T)
    (invert : Bool) :
    Stored (receiver x d n far invert (idle (T-n-1)) data) T
      (invert ^^ read data d n far) := by
  let ops := idle (T-n-1)
  let z := receiver x d n far invert ops data
  let qs := (invert,false)::ops
  obtain ⟨prior,_⟩ := arrives (invert:=invert) (ops:=ops) h ok
  have p : Agree 0 (ray z n) (Commands.program (qs++[]) n) := by
    rw [List.append_nil]
    exact prior
  have time : n+qs.length=T := by simp [qs,ops,idle];omega
  have a := (Commands.split qs [] p).1
  rw [← Carrier.add,Commands.program,time] at a
  have r := execute (invert:=invert) (ops:=ops) h ok 0
  rw [show n+1+ops.length+4*0=T by simp [ops,idle];omega,idle_run] at r
  exact ⟨a,r⟩

theorem Stored.hold (h : Stored z T b) (k : Nat) : ray z (T+4*k) 1=b := by
  rw [Carrier.add,Commands.hold h.aligned,h.result]

theorem Stored.difference (p : Stored x T false) (q : Stored y T true) (k : Nat) :
    ray x (T+k) 1 ≠ ray y (T+k) 1 := by
  induction k with
  | zero => rw [Nat.add_zero,p.result,q.result];decide
  | succ k ih =>
    have low (j : Int) (hj : j≤0) : ray x (T+k) j=ray background (T+k) j := by
      rw [Carrier.add,Carrier.add]
      exact p.aligned.after k j hj
    have same (j : Int) (hj : j≤0) : ray y (T+k) j=ray background (T+k) j := by
      rw [Carrier.add,Carrier.add]
      exact q.aligned.after k j hj
    rw [← Nat.add_assoc,Carrier.advance,Carrier.advance,low _ (by decide),low _ (by decide),
      same _ (by decide),same _ (by decide),show (1:Int)-1=0 by decide,Carrier.zero]
    simpa [localRule] using ih

/-- A single static program, independent of which of the two live
sources is attached. The time T is a readout time, not a stopping test. -/
structure Test (x y : Row) (d : Int) (T : Nat) : Prop where
  early : index x y d T<T
  first : First x y d (index x y d T)
  zero : Stored (judge x y d T x) T false
  one : Stored (judge x y d T y) T true

theorem correct_pair (h : ∃ t, t<T ∧ trace x d t ≠ trace y d t) : Test x y d T := by
  obtain ⟨lt,first⟩ := found h
  obtain ⟨hx,hy,ne⟩ := first.site
  refine ⟨lt,first,?_,?_⟩
  · simpa [judge] using store (x:=x) (fun _ _ => rfl) hx lt (read x d (index x y d T) (side x y d (index x y d T)))
  have yes : (read x d (index x y d T) (side x y d (index x y d T)) ^^
      read y d (index x y d T) (side x y d (index x y d T)))=true :=
    (show ∀ u v : Bool, u≠v → (u ^^ v)=true by decide) _ _ ne
  simpa only [judge,yes] using store first.prior hy lt (read x d (index x y d T) (side x y d (index x y d T)))

theorem Test.layout (p : Test x y d T) (u v : Row) :
    (∀ j : Int, j≤-56*T → judge x y d T u j=background j) ∧
    (∀ j, j<start x y d T → judge x y d T u j=judge x y d T v j) ∧
    ∀ t, Supplies (frame (judge x y d T u) t) (start x y d T) (frame u t) d := by
  refine ⟨fun j hj => left_background j ?_,fun _ lo => fixed _ lo,fun t => source t⟩
  have := p.early
  simp [budget,idle]
  omega

end Rule30.Transit.West
