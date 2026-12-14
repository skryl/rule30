import Rule30.TappedSelect
import Rule30.TappedRoute

namespace Rule30.Ruler.Tapped.Select
open Tracks
variable (e : Engine) (i t : Nat)

def probe (x : Row) (j m : Nat) :=
  frame x (e.spacing i*m) (e.fromSite (i+j))

theorem actual (k j m : Nat) :
    probe e i (row e i t k) j m = bitAt e i t (i+j) (k+m) := by
  rw [probe,step_row];rfl

private theorem edit (k j : Nat) (hj : j≤3) :
    ∃ y r, OneTap e (i+j) (row e i t k) y ∧
      (∀ l, l<e.fromSite (i+3) ∨ e.fromSite (i+j)<l → y l=row e i t k l) ∧
      ∀ a ≤ 3, ∀ m, probe e i y a m=bitAt e i t (i+a) (k+r+m) := by
  let n := i+j
  let d := 3-j
  let s := atStep e i t k
  obtain ⟨r,_,odd,h⟩ := align e n s d
  let y := patch e n s d r
  obtain ⟨one,other⟩ := single e n s odd h
  have endpt : n+d=i+3 := by unfold n d;omega
  have eq : ∀ l ≥ e.fromSite (i+3), y l=row e i t (k+2^j*r) l := by
    intro l hl
    unfold y patch
    rw [endpt,if_pos hl]
    unfold n s row atStep
    rw [scale e i j,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add]
  refine ⟨y,2^j*r,one,?_,?_⟩
  · intro l hl
    rcases hl with lo|hi
    · exact if_neg (by rw [endpt];omega)
    rw [eq l (by
      by_cases same : j=3
      · rw [← same];exact Int.le_of_lt hi
      have := order e (a:=i+j) (b:=i+3) (by omega)
      omega)]
    unfold row atStep
    rw [Nat.mul_add,← Nat.mul_assoc,← scale e i j,
      show t+(e.spacing i*k+e.spacing (i+j)*r)=e.spacing (i+j)*r+(t+e.spacing i*k) by omega]
    exact e.intact (i+j) r _ l hi
  intro a ha m
  have le : e.fromSite (i+3)≤e.fromSite (i+a) := by
    by_cases same : a=3
    · rw [same];omega
    exact Int.le_of_lt (order e (by omega))
  rw [probe,same eq _ _ le,step_row];rfl

private theorem snapshot {k j : Nat} {y : Row} {r : Nat}
    (one : OneTap e (i+j) (row e i t k) y)
    (eq : ∀ a ≤ 3, ∀ m, probe e i y a m=bitAt e i t (i+a) (k+r+m))
    (a : Nat) (ha : a≤3) :
    bitAt e i t (i+a) (k+r)=(bitAt e i t (i+a) k ^^ decide (a=j)) := by
  have p := eq a ha 0
  rw [probe,Nat.mul_zero,origin,one,Nat.add_zero] at p
  simpa only [bitAt,Nat.add_left_cancel_iff] using p.symm

variable {e i t}

theorem switch {p : Choice} (h : (wires e i t).Works p)
    (k : Nat) (armed : (wires e i t).b k = p.base) :
    let x := row e i t k
    ∃ y, OneTap e i x y ∧
      (∀ l, l<e.fromSite (i+3) ∨ e.fromSite i<l → y l=x l) ∧
      probe e i y 1 p.stride ≠ probe e i x 1 p.stride ∧
      probe e i y 2 p.stride ≠ probe e i x 2 p.stride := by
  let q := wires e i t
  obtain ⟨y,r,one,area,eq⟩ := edit e i t k 0 (by decide)
  have a : q.a (k+r)= !q.a k := by
    simpa [q,wires] using snapshot e i t one eq 0 (by decide)
  have b : q.b (k+r)=q.b k := by
    simpa [q,wires] using snapshot e i t one eq 1 (by decide)
  have d : q.d (k+r)=q.d k := by
    simpa [q,wires] using snapshot e i t one eq 2 (by decide)
  dsimp only
  refine ⟨y,one,area,?_⟩
  rw [eq 1 (by decide),eq 2 (by decide),actual,actual]
  change q.b (k+r+p.stride) ≠ q.b (k+p.stride) ∧ q.d (k+r+p.stride) ≠ q.d (k+p.stride)
  have orig := h.write k armed
  have alt := h.write (k+r) (b.trans armed)
  change Works q p at h
  unfold q at a b d ⊢
  rw [orig.1,orig.2,alt.1,alt.2,a,b,d]
  simp

def relay (e : Engine) (i : Nat) (p : Choice) (x : Row) :=
  if x (e.fromSite i) = p.polarity then
    x (e.fromSite (i+2)) ^^ probe e i x 2 2
  else
    probe e i x 3 p.lag ^^ probe e i x 3 (p.lag+4)

private theorem read {p : Choice} (h : (wires e i t).Works p)
    (k : Nat) (x : Row)
    (eq : ∀ a ≤ 3, ∀ m, probe e i x a m=bitAt e i t (i+a) (k+m)) :
    relay e i p x =
      if x (e.fromSite i)=p.polarity then x (e.fromSite (i+1)) ^^ p.left
      else x (e.fromSite (i+2)) ^^ p.right := by
  have z (a : Nat) (ha : a≤3) :
      x (e.fromSite (i+a))=bitAt e i t (i+a) k := by
    simpa [probe,origin] using eq a ha 0
  have zero : x (e.fromSite i)=bitAt e i t i k := z 0 (by decide)
  unfold relay
  rw [eq 2 (by decide),eq 3 (by decide),eq 3 (by decide),← Nat.add_assoc k,
      z 2 (by decide),z 1 (by decide),zero]
  let q := wires e i t
  change (if q.a k=p.polarity then q.d k ^^ q.d (k+2)
      else q.z (k+p.lag) ^^ q.z (k+p.lag+4)) =
    (if q.a k=p.polarity then q.b k ^^ p.left else q.d k ^^ p.right)
  change Works q p at h
  split
  · rename_i a;rw [h.left k a];simp [Bool.xor_assoc]
  rename_i a
  rw [h.right k ((show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ a)]
  simp [Bool.xor_assoc]

theorem selective {p : Choice} (h : (wires e i t).Works p) (k j : Nat) (hj : j=1 ∨ j=2) :
    let x := row e i t k
    let chosen := if x (e.fromSite i)=p.polarity then 1 else 2
    ∃ y, OneTap e (i+j) x y ∧
      (∀ l, l<e.fromSite (i+3) ∨ e.fromSite (i+j)<l → y l=x l) ∧
      (relay e i p y ≠ relay e i p x ↔ j=chosen) := by
  obtain ⟨y,r,one,area,eq⟩ := edit e i t k j (by omega)
  dsimp only
  refine ⟨y,one,area,?_⟩
  rw [read h (k+r) y eq,read h k _ (fun a _ m => actual e i t k a m),one,one,one]
  rcases hj with rfl|rfl <;> split <;> simp_all

/-- The same conditions recur for either branch and either choice of
initial D and Z bits, starting arbitrarily late on the single orbit. -/
theorem occurs {p : Choice} (_h : (wires e i t).Works p) (m : Nat) (sel d z : Bool) :
    let q := wires e i t
    ∃ n, m≤n ∧ n<m+16 ∧ q.b (n+1)=p.base ∧
      (q.a (n+1) ^^ p.polarity)=sel ∧ q.d (n+1)=d ∧ q.z (n+1)=z := by
  let q := wires e i t
  obtain ⟨k,lt,a,b,c,u⟩ := (q.later (m+1)).all_raw (sel ^^ p.polarity) p.base d z
  change q.a (m+1+k)=_ at a
  change q.b (m+1+k)=_ at b
  change q.d (m+1+k)=_ at c
  change q.z (m+1+k)=_ at u
  refine ⟨m+k,by omega,by omega,?_⟩
  rw [show m+k+1=m+1+k by omega]
  exact ⟨b,by change (q.a _ ^^ p.polarity)=sel;rw [a];simp,c,u⟩

theorem route {p : Choice} (h : (wires e i t).Works p) (n : Nat)
    (armed : (wires e i t).b (n+1)=p.base) :
    let u := row e i t n
    let x := row e i t (n+1)
    let y := row e i t (n+1+p.stride)
    let sel := x (e.fromSite i) ^^ p.polarity
    x (e.fromSite i)= !u (e.fromSite i) ∧
    y (e.fromSite (i+1))=(x (e.fromSite (i+1)) ^^ sel) ∧
    y (e.fromSite (i+2))=(x (e.fromSite (i+2)) ^^ !sel) ∧
    (if y (e.fromSite i)=p.polarity then 1 else 2)=(if sel then 1 else 2) ∧
    relay e i p y=(if sel then y (e.fromSite (i+1)) ^^ p.left
      else y (e.fromSite (i+2)) ^^ p.right) := by
  obtain ⟨a,b,d,_⟩ := (wires e i t).route h n armed
  let q := wires e i t
  have flip : q.a (n+1+p.stride)= !q.a (n+1) := by
    rcases h.stride with c|c
    · rw [c,q.a1]
    rw [c,show n+1+3=n+1+1+(1+1) by omega,q.a1.double,q.a1]
  have psel : row e i t (n+1+p.stride) (e.fromSite i)=p.polarity ↔
      (row e i t (n+1) (e.fromSite i) ^^ p.polarity)=true := by
    change q.a _=p.polarity ↔ (q.a _ ^^ p.polarity)=true
    rw [flip]
    cases q.a (n+1) <;> cases p.polarity <;> decide
  dsimp only
  refine ⟨a,b,d,?_,?_⟩
  · simp only [psel]
  rw [read h _ _ (fun a _ m => actual e i t _ a m)]
  simp only [psel]

end Rule30.Ruler.Tapped.Select
