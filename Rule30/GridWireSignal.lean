import Rule30.GridWireBase

/-!
At the first high, every station in the previously clear interval
passes the generated signal on. The statements about replacing one
cell are causal checks. The run producing the signal gets no edit.
-/
namespace Rule30.Grid.Wire
open DelayWord
open Ruler (frame)

theorem copy {w : Digits} {j n : Nat} (h : clear w j n) :
    run (row w) (2*n) (site j)=w (j+n) := by
  let r := site (j+n)
  let y := replace (row w) r false
  have q : ∀ i,r-1<i → i≤site j+1 → y i=pad i := by
    intro i l u
    by_cases e : i=r
    · rw [e,show y r=false by simp [y,replace]]
      exact (low _).symm
    rw [show y i=row w i by simp [y,replace,e]]
    exact interval h i (by unfold r at *;omega) u
  have v : frame y (2*n) r=false := by
    rw [Ruler.frame,show r+↑(2*n)=site j from positions _ _,
      still q (by unfold site;omega) _ _ (by have : r+↑(2*n)=site j := positions _ _;omega)
        (by omega),low]
  have f := Ladder.toggle (z:=row w) (u:=y) (j:=r)
    (fun i l => by simp [y,replace,show i≠r by omega]) (2*n)
  rw [v,show y r=false by simp [y,replace],Bool.xor_false,Bool.xor_false,
    show row w r=w (j+n) from literal _ _,Ruler.frame,show r+↑(2*n)=site j from positions _ _] at f
  exact f

theorem arrival {w : Digits} {j n : Nat} (h : source w j n) :
    first (row w) (site j) (2*n) :=
  ⟨(copy h.1).trans h.2,quiet h.1⟩

theorem scan (w : Digits) (j n : Nat) :
    clear w j n ∨ ∃ k<n,source w j k := by
  induction n with
  | zero => exact .inl (fun k l => by omega)
  | succ n ih =>
    rcases ih with h | ⟨k,l,u⟩
    · cases e : w (j+n) with
      | false =>
        left
        intro k l
        by_cases f : k=n
        · rw [f,e]
        exact h k (by omega)
      | true => exact .inr ⟨n,by omega,h,e⟩
    exact .inr ⟨k,by omega,u⟩

theorem by_time (w : Digits) (j t : Nat) :
    (∃ u≤t,run (row w) u (site j)=true) ↔ ∃ k,2*k≤t ∧ source w j k := by
  constructor
  · rintro ⟨u,l,m⟩
    rcases scan w j (u/2+1) with q | ⟨k,f,g⟩
    · rw [quiet q u (by omega)] at m
      contradiction
    exact ⟨k,by omega,g⟩
  rintro ⟨k,l,m⟩
  exact ⟨2*k,l,(arrival m).1⟩

theorem exact_time (w : Digits) (j t : Nat) :
    first (row w) (site j) t ↔ ∃ n,t=2*n ∧ source w j n := by
  constructor
  · intro h
    obtain ⟨k,l,g⟩ := (by_time w j t).mp ⟨t,by omega,h.1⟩
    refine ⟨k,?_,g⟩
    by_cases d : t=2*k
    · exact d
    have u := (arrival g).1
    rw [h.2 _ (by omega)] at u
    contradiction
  rintro ⟨n,rfl,g⟩
  exact arrival g

/-- A fixed raw bit detects a high at any depth. No maximum depth or
read time occurs in the circuit or on either side of the equivalence. -/
theorem detects (w : Digits) :
    (∃ t,run (row w) t (-31)=true) ↔ ∃ n,w n=true := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,g⟩ := (by_time w 0 t).mp ⟨t,by omega,h⟩
    exact ⟨0+n,g.2⟩
  rintro ⟨n,h⟩
  rcases scan w 0 (n+1) with q | ⟨k,_,g⟩
  · have b := q n (by omega)
    rw [Nat.zero_add,h] at b
    contradiction
  exact ⟨2*k,(arrival g).1⟩

theorem suffix {w : Digits} {j n : Nat} (h : clear w j n) (k : Nat) (l : k≤n) :
    clear w (j+k) (n-k) := by
  intro i g
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem intermediate {w : Digits} {j n : Nat} (h : source w j n)
    (k : Nat) (l : k≤n) : first (row w) (site (j+k)) (2*(n-k)) :=
  arrival ⟨suffix h.1 k l,by rw [show j+k+(n-k)=j+n by omega,h.2]⟩

/-- The pulse at each intermediate station suffices to set the final
bit. All other cells, including the rest of the moving data, are held
at their genuine values in this one-cell sensitivity test. -/
theorem relay {w : Digits} {j n : Nat} (h : clear w j n)
    (k : Nat) (l : k≤n) (d : Bool) :
    let y := run (row w) (2*(n-k))
    run (replace y (site (j+k)) d) (2*k) (site j)=d := by
  let y := run (row w) (2*(n-k))
  let r := site (j+k)
  have a : y r=w (j+n) := by
    rw [show y r=w (j+k+(n-k)) from copy (suffix h k l),show j+k+(n-k)=j+n by omega]
  have b : frame y (2*k) r=w (j+n) := by
    rw [Ruler.frame,show r+↑(2*k)=site j from positions _ _]
    unfold y
    rw [←run_add,show 2*(n-k)+2*k=2*n by omega,copy h]
  have f := Ladder.toggle (z:=replace y r d) (u:=y) (j:=r)
    (fun i g => by simp [replace,show i≠r by omega]) (2*k)
  rw [a,b,show replace y r d r=d by simp [replace],
    Ruler.frame,show r+↑(2*k)=site j from positions _ _] at f
  exact f.trans ((show ∀ b c : Bool,(b ^^ c ^^ c)=b by decide) _ _)

end Rule30.Grid.Wire
