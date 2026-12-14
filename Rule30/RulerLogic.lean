import Rule30.RulerCarry

/-!
A recurring two-control gate at every activated digit. The controls
are the incoming program trit and the current digit, and the target is
the adjacent cell. All four choices for the digit and target are valid.
At every other encounter this write controls a second physical update.
-/
namespace Rule30.Ruler.Logic
open Packet Plan.Packed
open Weighted (code pad)
open Engine (rem20)

def wait (r : Fin 20) :=
  [2,2,7,3,7,4,8,5,7,12,8,8,12,14,15,10,14,11,13,12][r.val]!

def control (r : Fin 20) (q : Bool) := q ^^ Nat.testBit 0x997e3 r.val
def data (r : Fin 20) (b : Bool) := b ^^ Nat.testBit 0x725c5 r.val
def target (r : Fin 20) (c : Bool) := c ^^ Nat.testBit 0x40198 r.val
def change (r : Fin 20) (q : Bool) :=
  Nat.testBit 0x20080 r.val ^^ (q && Nat.testBit 0x10 r.val)

def update (r : Fin 20) (q b c : Bool) :=
  target r c ^^ (control r q && data r b)

def padding (r : Fin 20) := code pad >>> (20-r.val)
def word (r : Fin 20) (q : Bool) := join 1 r.val (padding r) (trit.state (pulse q))
def pair (b c : Bool) := c.toNat + 2*b.toNat

private theorem table : ∀ (r : Fin 20) (q b c : Bool),
    2+2*wait r ≤ 2+(r.val+16) ∧
    let z := evolve (join 1 2 (pair b c) (word r q)) (wait r)
    z.testBit 0 = update r q b c ∧ z.testBit 1 = (b ^^ change r q) := by
  decide +kernel

/-- Inverting the packet selector and inverting the digit have a
nonzero mixed difference, independently of the target and alignment. -/
theorem nonlinear : ∀ (r : Fin 20) (q b c : Bool),
    (update r q b c ^^ update r (!q) b c ^^
     update r q (!b) c ^^ update r (!q) (!b) c) = true := by decide +kernel

def Interface (x : Row) (j : Int) (r : Fin 20) (q : Bool) :=
  Has x (j+1) (r.val+16) (word r q)

variable {x y : Row} {j : Int} {r : Fin 20} {q : Bool}

private theorem two (x : Row) (j : Int) :
    Has x (j-1) 2 (pair (x j) (x (j-1))) := by
  have eq : ∀ b c, (pair b c).testBit 0 = c ∧ (pair b c).testBit 1 = b := by decide
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with e|e
  · rw [e,Int.natCast_zero,Int.add_zero]
    exact (eq _ _).1
  · rw [e,Int.natCast_one,Int.sub_add_cancel]
    exact (eq _ _).2

theorem Interface.gate (h : Interface x j r q) :
    frame x (wait r) (j-1) = update r q (x j) (x (j-1)) ∧
    frame x (wait r) j = (x j ^^ change r q) := by
  have a : Has x (j-1+↑(2:Nat)) (r.val+16) (word r q) := by
    rw [show j-1+↑(2:Nat) = j+1 by omega]
    exact h
  obtain ⟨fit,lo,hi⟩ := table r q (x j) (x (j-1))
  have out := ((two x j).append a).after (wait r) fit
  rw [out 0 (by decide),Int.natCast_zero,Int.add_zero] at lo
  rw [out 1 (by decide),show j-1+↑(wait r)+↑(1:Nat) = j+↑(wait r) by omega] at hi
  exact ⟨lo,hi⟩

theorem Interface.forward (h : Interface x j r q) (active : x j = change r q) :
    frame x (wait r+1) (j-2) =
      (frame x (wait r) (j-2) ^^ update r q (x j) (x (j-1))) := by
  have eq := h.gate
  have z : frame x (wait r) j = false := by rw [eq.2,active];simp
  rw [add,← eq.1]
  generalize an : frame x (wait r) = w at z ⊢
  rw [frame,run,run,step,localRule,Int.natCast_one,show j-2+1=j-1 by omega,
      show j-1-1=j-2 by omega,Int.sub_add_cancel,z,Bool.or_false]

def set (x : Row) (j : Int) (b c : Bool) : Row := fun i =>
  if i = j then b else if i = j-1 then c else x i

theorem writes (x : Row) (j : Int) (b c : Bool) :
    set x j b c j = b ∧ set x j b c (j-1) = c ∧
    ∀ k, k ≠ j → k ≠ j-1 → set x j b c k = x k := by
  simp [set,show j-1 ≠ j by omega]
  intro k h h'
  simp [h,h']

variable (e : Engine)

def atTap (i : Nat) := e.arrival (e.tap i/20)
def align (i : Nat) := rem20 (e.tap i)
def sample (i m : Nat) := frame e.x (e.spacing i*m+atTap e i)

theorem loaded (i m : Nat) :
    Interface (sample e i m) (e.fromSite i) (align e i) e.flag := by
  obtain ⟨a,p,_⟩ := e.last i m
  have w : Has (sample e i m) (e.fromSite i+1) (align e i).val (padding (align e i)) := by
    intro k hk
    change k < e.tap i%20 at hk
    have o := p (e.tap i-1-k) (by omega) (by omega)
    rw [padding,Nat.testBit_shiftRight]
    change (code pad).testBit (20-e.tap i%20+k) = _
    rw [show 20-e.tap i%20+k=19-(e.tap i-1-k)%20 by omega,← o]
    unfold sample atTap Engine.fromSite site
    congr 1
    omega
  apply w.append
  rw [show e.fromSite i+1+↑(align e i).val = -20*↑(e.tap i/20) by
    unfold Engine.fromSite site align rem20; dsimp only;omega]
  exact a

def Valid (i : Nat) (x : Row) :=
  ∀ k > e.fromSite i, x k = sample e i 0 k

theorem ordinary (i : Nat) : Valid e i (sample e i 0) := fun _ _ => rfl

theorem edited (i : Nat) (b c : Bool) :
    Valid e i (set (sample e i 0) (e.fromSite i) b c) := by
  intro k h
  exact (writes _ _ _ _).2.2 k (by omega) (by omega)

variable {e} {i : Nat}

theorem Valid.ready (h : Valid e i x) :
    Interface x (e.fromSite i) (align e i) e.flag := by
  intro k hk
  rw [h _ (by omega)]
  exact loaded e i 0 k hk

theorem Valid.cycles (h : Valid e i x) (m : Nat) :
    Valid e i (frame x (e.spacing i*m)) := by
  intro k hk
  rw [same (a:=e.fromSite i+1) (fun j hj => h _ (by omega)) _ _ (by omega)]
  simp only [sample,Nat.mul_zero,Nat.zero_add,← add]
  rw [Nat.add_comm]
  exact e.intact i m _ k hk

theorem Valid.digit (h : Valid e i x) (m : Nat) :
    frame x (e.spacing i*m) (e.fromSite i) = (x (e.fromSite i) ^^ decide (m%2=1)) := by
  let a := sample e i 0
  have p : frame a (e.spacing i*m) (e.fromSite i) =
      (a (e.fromSite i) ^^ decide (m%2=1)) := by
    simp only [a,sample,Nat.mul_zero,Nat.zero_add,← add]
    rw [Nat.add_comm]
    exact e.parity _ _ _
  by_cases eq : x (e.fromSite i) = a (e.fromSite i)
  · have right (j : Int) (hj : e.fromSite i ≤ j) : x j = a j := by
      by_cases same : j=e.fromSite i
      · rw [same,eq]
      exact h _ (by omega)
    rw [same right _ _ (Int.le_refl _),p,eq]
  have z := (front (x:=x) (y:=a) ⟨eq,h⟩ (e.spacing i*m)).1
  rw [p] at z
  exact (show ∀ b c d r : Bool, b ≠ c → d ≠ (c ^^ r) → d=(b ^^ r) by decide)
      _ _ _ _ eq z


theorem Valid.operates (h : Valid e i x) (m : Nat) :
    let t := e.spacing i*m
    let r := align e i
    let j := e.fromSite i
    let b := x j ^^ decide (m%2=1)
    frame x (t+wait r) (j-1) = update r e.flag b (frame x t (j-1)) ∧
    frame x (t+wait r) j = (b ^^ change r e.flag) ∧
    (b = change r e.flag → frame x (t+wait r+1) (j-2) =
      (frame x (t+wait r) (j-2) ^^ frame x (t+wait r) (j-1))) := by
  dsimp only
  have a := (h.cycles m).ready
  rw [← h.digit m, Nat.add_assoc, add x (e.spacing i*m),add x (e.spacing i*m)]
  exact ⟨a.gate.1,a.gate.2,fun eq => by rw [a.forward eq,a.gate.1]⟩

theorem Valid.enables (h : Valid e i x) (m : Nat) :
    let t := e.spacing i*m + wait (align e i)
    let u := e.spacing i*(m+1) + wait (align e i)
    frame x t (e.fromSite i) ≠ frame x u (e.fromSite i) := by
  dsimp only
  rw [(h.operates m).2.1,(h.operates (m+1)).2.1]
  simp
  omega

private theorem downstream (h : ∀ k > j, x k = y k) (t : Nat) :
    frame x t j = (x j ^^ (y j ^^ frame y t j)) := by
  by_cases p : x j = y j
  · have e : ∀ k ≥ j, x k = y k := by
      intro k hk
      by_cases eq : k=j
      · rw [eq,p]
      exact h _ (by omega)
    simp [same e t j (Int.le_refl _),p]
  exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → c = (a ^^ (b ^^ d)) by decide)
    _ _ _ _ p (front (x:=x) (y:=y) ⟨p,h⟩ t).1

theorem Valid.alternate (h : Valid e i x) (m : Nat) :
    ∀ k > e.fromSite i-1, frame x (e.spacing i*(m+1)) k = frame x (e.spacing i*m) k ∨
      k = e.fromSite i := by
  intro k hk
  by_cases eq : k=e.fromSite i
  · exact .inr eq
  exact .inl (((h.cycles _ ) k (by omega)).trans ((h.cycles m) k (by omega)).symm)

theorem Valid.shift (h : Valid e i x) :
    ∃ a : Nat, a ≤ 1 ∧ ∀ k > e.fromSite i-1, x k = sample e i a k := by
  by_cases eq : x (e.fromSite i) = sample e i 0 (e.fromSite i)
  · refine ⟨0,by decide,?_⟩
    intro k hk
    by_cases same : k=e.fromSite i
    · rw [same,eq]
    exact h _ (by omega)
  refine ⟨1,by decide,?_⟩
  intro k hk
  by_cases same : k=e.fromSite i
  · rw [same]
    have ne : sample e i 1 (e.fromSite i) ≠ sample e i 0 (e.fromSite i) := by
      simp only [sample,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
      exact (e.shift i _).1
    exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a=b by decide) _ _ _ eq ne
  rw [h _ (by omega)]
  simp only [sample,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
  exact (e.shift i _).2 k (by exact show e.fromSite i < k by omega) |>.symm

/-- Whether the two physical edits persist can be checked using only
two consecutive phases of the original orbit. -/
theorem Valid.returned (h : Valid e i x) :
    let j := e.fromSite i
    ∃ a : Nat, a ≤ 1 ∧ ∀ m : Nat,
      frame x (e.spacing i*m) (j-1) =
        (x (j-1) ^^ (sample e i a (j-1) ^^ sample e i (a+m) (j-1))) := by
  obtain ⟨a,ha,p⟩ := h.shift
  refine ⟨a,ha,?_⟩
  intro m
  rw [downstream p]
  simp only [sample,← add,Nat.mul_add,show e.spacing i*a+atTap e i+e.spacing i*m =
    e.spacing i*a+e.spacing i*m+atTap e i by omega]

def adjacent (e : Engine) (i : Nat) := decide (e.tap (i+1) = e.tap i+1)

/-- Every two activations, the adjacent target itself toggles precisely
when it is the next digit. This remains true for all four inputs. -/
theorem Valid.two_steps (h : Valid e i x) :
    let j := e.fromSite i
    frame x (e.spacing i*2) (j-1) = (x (j-1) ^^ adjacent e i) := by
  obtain ⟨a,_,p⟩ := h.returned
  dsimp only
  rw [p 2]
  have right : sample e i (a+2) (e.fromSite i-1) =
      (sample e i a (e.fromSite i-1) ^^ adjacent e i) := by
    have grow := e.grows i
    have pos := e.shift (i+1) (e.spacing i*a+atTap e i)
    rw [sample,show e.spacing i*(a+2)+atTap e i =
      e.spacing (i+1)+(e.spacing i*a+atTap e i) by rw [e.twice,Nat.mul_add]; omega]
    unfold Engine.fromSite adjacent site
    by_cases eq : e.tap (i+1) = e.tap i+1
    · rw [decide_eq_true eq,show (-1:Int)-↑(e.tap i)-1 = site (e.tap (i+1)) by unfold site;omega]
      exact (show ∀ a b : Bool, a ≠ b → a=(b ^^ true) by decide) _ _ pos.1
    · rw [decide_eq_false eq,Bool.xor_false]
      exact pos.2 _ (by unfold site;omega)
  rw [right]
  exact (show ∀ a b c : Bool, (a ^^ (b ^^ (b ^^ c))) = (a ^^ c) by decide) _ _ _

/-- One freely selected target cell at the first visit changes the write
at every later visit. All other cells, including the source, start equal. -/
theorem target_matters (e : Engine) (i : Nat) (b : Bool) (m : Nat) :
    let j := e.fromSite i
    let x := set (sample e i 0) j b false
    let y := set (sample e i 0) j b true
    let t := e.spacing i*m+wait (align e i)
    frame x t (j-1) ≠ frame y t (j-1) ∧
    frame x t j = frame y t j := by
  let j := e.fromSite i
  have edge : Rightmost (set (sample e i 0) j b false) (set (sample e i 0) j b true) (j-1) := by
    constructor
    · rw [(writes _ _ _ _).2.1,(writes _ _ _ _).2.1];decide
    intro k hk
    simp [set,show k ≠ j-1 by omega]
  have out := front edge (e.spacing i*m+wait (align e i))
  exact ⟨out.1,out.2 _ (by unfold j;omega)⟩

end Rule30.Ruler.Logic
