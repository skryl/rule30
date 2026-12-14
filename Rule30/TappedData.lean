import Rule30.TappedWords

/-!
Arbitrary literal tap data and the decisions made from these data.
Setting the taps consults only their initial values, never a selector.
The stream of decisions is another triangular permutation.
-/
namespace Rule30.Ruler.Tapped.Flow

def input (x : Row) (i : Nat) := x (ruler.fromSite i)
def outputs (x : Row) (i : Nat) :=
  let u := issue x (i/2)
  if i%2=0 then u.active else u.delayed

def raw (k : Nat) := input (phase k)
def route (k : Nat) := outputs (phase k)

theorem literal : Digital raw := by
  intro i k
  have m := (ruler.shift i (384*k)).1
  rw [spacing,← Nat.mul_add,Nat.add_comm (2^i)] at m
  exact Bool.eq_not_of_ne m

theorem act (x : Row) (j : Nat) :
    outputs x (2*j)=(issue x j).active := by
  simp [outputs,show 2*j%2=0 by omega,show 2*j/2=j by omega]

theorem wait_bit (x : Row) (j : Nat) :
    outputs x (2*j+1)=(issue x j).delayed := by
  simp [outputs,show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]

theorem batched (k j m : Nat) :
    let q := tracks (absolute k j) j
    issue (phase (k+4^j*m)) j =
      ⟨q.a m,q.b m ^^ (config q).base,config q⟩ := by
  rw [issue,current,aligned,inspect_frame,view_shift,command_later]

theorem issued (k j : Nat) :
    let q := tracks (absolute k j) j
    issue (phase k) j =
      ⟨q.a 0,q.b 0 ^^ (config q).base,config q⟩ := by
  rw [issue,current,inspect_frame]
  rfl

theorem swap (k j : Nat) :
    (issue (phase (k+4^j)) j).active= !(issue (phase k) j).active := by
  have p := batched k j 1
  rw [Nat.mul_one] at p
  rw [p,issued k j]
  let q := tracks (absolute k j) j
  change (q.a 1)= !(q.a 0)
  rw [show q.a 1= !q.a 0 from q.a1 0]

theorem defer (k j : Nat) :
    (issue (phase (k+4^j*2)) j).delayed= !(issue (phase k) j).delayed := by
  rw [batched,issued k j]
  let q := tracks (absolute k j) j
  change (q.b 2 ^^ (config q).base)= !(q.b 0 ^^ (config q).base)
  rw [show q.b 2= !q.b 0 from q.b2 0]
  cases q.b 0 <;> cases (config q).base <;> rfl

theorem decisions : Digital route := by
  intro i k
  let j := i/2
  have h : i=2*j ∨ i=2*j+1 := by omega
  unfold route
  rcases h with a|a
  · rw [a,act,act,Nat.pow_mul]
    exact swap k j
  rw [a,wait_bit,wait_bit,Nat.pow_succ,Nat.pow_mul]
  exact defer k j

/-- A row encoding finite literal data. Its construction does not use
arrival times, waits, settings or any of the write outputs. -/
def index (w : List Bool) := dial raw w w.length
def data (w : List Bool) := phase (index w)

theorem finite (w : List Bool) (j : Int)
    (outside : j<14-768*↑(index w) ∨ 14<j) : data w j=background j :=
  Ruler.finite _ _ outside

theorem bound (w : List Bool) : index w<2^w.length := small _ _ _

theorem read_data (w : List Bool) {i : Nat} (lt : i<w.length) :
    data w (ruler.fromSite i)=w[i] := by
  have r := literal.reads w w.length i lt
  simpa only [bit,List.getElem?_eq_getElem lt,Option.getD_some] using r

theorem transport (k l n : Nat) :
    (∀ i<n, input (phase k) i=input (phase l) i) ↔
    (∀ i<n, outputs (phase k) i=outputs (phase l) i) :=
  (literal.prefix_mod k l n).trans (decisions.prefix_mod k l n).symm

theorem prefix_data (v w : List Bool) (n : Nat) (hn : n≤v.length) (hm : n≤w.length) :
    (∀ i, (h : i<n) → v[i]'(by omega)=w[i]'(by omega)) ↔
    (∀ i<n, outputs (data v) i=outputs (data w) i) := by
  rw [data,data,← transport]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [← read_data v (by omega : i<v.length),← read_data w (by omega : i<w.length)]
  rfl

theorem first_change (v w : List Bool) {n : Nat} (hn : n<v.length) (hm : n<w.length)
    (same : ∀ i, (h : i<n) → v[i]'(by omega)=w[i]'(by omega)) (ne : v[n]≠w[n]) :
    (∀ i<n, outputs (data v) i=outputs (data w) i) ∧
      outputs (data v) n≠outputs (data w) n := by
  have a := (prefix_data v w n (by omega) (by omega)).mp same
  refine ⟨a,fun eq => ne ((prefix_data v w (n+1) hn hm).mpr ?_ n (by omega))⟩
  intro i h
  by_cases e : i=n
  · rw [e,eq]
  exact a _ (by omega)

/-- If a chosen instruction stream is wanted, this inverse gives the
literal raw data to place at the taps. -/
def compile (ops : List Bool) := word (raw (dial route ops ops.length)) ops.length

theorem compiled (ops : List Bool) : index (compile ops)=dial route ops ops.length := by
  rw [index,show (compile ops).length=ops.length by simp [compile,word]]
  have a := literal.inverse (compile ops) (dial route ops ops.length) ops.length
    (fun i lt => (bit_word _ lt).symm)
  rw [a,Nat.mod_eq_of_lt (small _ _ _)]

theorem execute (ops : List Bool) {i : Nat} (h : i<ops.length) :
    outputs (data (compile ops)) i=ops[i] := by
  rw [data,compiled]
  have p := decisions.reads ops ops.length i h
  simpa only [bit,List.getElem?_eq_getElem h,Option.getD_some] using p

end Rule30.Ruler.Tapped.Flow
