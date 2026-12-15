import Rule30.DoubleTapeThird

/-!
Two unbounded spatial magnitudes. In the three-edit board a unit moves
from the second to the first every 2020 ticks until the second is zero.
The alternative launch first makes the opposite transfer. Both produce
a live zero-dependent Rule 30 write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape

/-- All checkpoints on one orbit, including the first zero. The last
four values are an actual neighborhood and its one-step image. -/
theorem machine (w a b : Nat) (le : a≤w) (i : Nat) (hi : i≤b) :
    let x := board w a b
    let t := 2020*i
    let p := dock w+2020*i
    Registers (run x t) p (a+i) (b-i) ∧
    run x t 200=decide (a+i≠0) ∧
    run x t (p+1684)=decide (i<b) ∧
    run x (t+1870) (p+1869)=true ∧ run x (t+1870) (p+1870)=false ∧
    run x (t+1870) (p+1871)=decide (i<b) ∧
    run x (t+1871) (p+1870)=decide (i=b) := by
  have h := (installed w a b le).transfer i hi
  have t : decide (b-i≠0)=decide (i<b) := decide_eq_decide.mpr (by omega)
  have z : decide (b-i=0)=decide (i=b) := decide_eq_decide.mpr (by omega)
  obtain ⟨r,s,u,v⟩ := h.right.write
  dsimp only
  rw [run_add, run_add _ (2020*i) 1871]
  exact ⟨h,h.left.test,h.right.gap.test.trans t,r,s,u.trans t,v.trans z⟩

/-- One unmodified trajectory first drains the left count into the
right (outward) and then drains right back into left. The two zero
flags here have opposite polarities. -/
theorem return_pair (a b k : Nat) (le : k≤a+b) :
    let y := run (launch a b) (date a k)
    Record k (fun j => y (hub a+j)) ∧
    Incoming y (origin a k) (a+b-k) ∧
    y (hub a+3)=decide (k=0) ∧ y (reader a k)=decide (k<a+b) ∧
    run (launch a b) (date a k+1871) (gateSite a k)=decide (k=a+b) := by
  obtain ⟨r,_,_,_,v⟩ := write a b k le
  refine ⟨growing _ _ _,incoming _ _ _ le,(growing a b k).zero,r,?_⟩
  rw [v,r]
  by_cases z : k=a+b
  · simp [z]
  simp [z,show k<a+b by omega]

/-- One physical clearing at a return checkpoint can shorten the
incoming counter, changing the subsequent detector time on that run. -/
theorem shorter (a b k d : Nat) (lt : d<a+b-k) :
    run (launch a b) (date a k) (cell a k d)=true ∧
    ∀ i≤d, run (changed a b k d) (2020*i+1871)
      (gateSite a (k+i))=decide (i=d) := by
  obtain ⟨u,v⟩ := (incoming a b k (by omega)).shorten lt
  rw [show origin a k+1684+1818*d=cell a k d by unfold cell origin reader;omega] at u v
  refine ⟨u,?_⟩
  intro i hi
  rw [changed,run_add,
    show gateSite a (k+i)=origin a k+2020*i+1870 by unfold gateSite origin;omega]
  exact (v.step i hi).write.2.2.2.trans (decide_eq_decide.mpr (by omega))


/-- Two additional data cells, with no dependence on the incoming count. -/
def loaded (w a b : Nat) (p r : Bool) : Row := fun j =>
  if j=dock w-3 then p else if j=dock w-2 then !r else board w a b j

theorem load (w a b : Nat) (le : a≤w) (p r : Bool) :
    let x := loaded w a b p r
    Registers x (dock w) a b ∧ x (dock w-3)=p ∧ x (dock w-2)=(!r) := by
  have h := installed w a b le
  refine ⟨⟨h.left.copy ?_,h.right.copy ?_,h.apart⟩,?_,?_⟩
  · intro j hj
    unfold leftCell at hj
    unfold loaded dock
    rw [if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [loaded,if_neg (by omega),if_neg (by omega)]
  · rw [loaded,if_pos rfl]
  rw [loaded,if_neg (by omega),if_pos rfl]

/-- The same program and two operand bits run through arbitrarily
many positive rounds. On the first zero the physical Toffoli output
changes from P XOR R to P. All sites use the original time-zero row. -/
theorem toffoli (w a b : Nat) (le : a≤w) (p r : Bool) (i : Nat) (hi : i≤b) :
    let x := loaded w a b p r
    let t := 2020*i
    let j := dock w+2020*i
    Registers (run x t) j (a+i) (b-i) ∧
    run x t (j-3)=p ∧ run x t (j-2)=(!r) ∧
    run x (t+1871) (j+1870)=decide (i=b) ∧
    run x (t+1872) (j+1869)=(p ^^ (r && decide (i<b))) ∧
    run x (t+1872) (j+1870)=r := by
  obtain ⟨h,u,v⟩ := load w a b le p r
  obtain ⟨m,n⟩ := h.right.carry i hi
  have s := h.transfer i hi
  have z := s.right.write.2.2.2
  have f := s.right.toffoli
  dsimp only
  rw [run_add _ _ 1871,run_add _ _ 1872]
  rw [m,n,u,v,Bool.not_not,
    show decide (b-i≠0)=decide (i<b) by exact decide_eq_decide.mpr (by omega)] at f
  exact ⟨s,m.trans u,n.trans v,z.trans (decide_eq_decide.mpr (by omega)),f⟩


/-- P and S are independent of both magnitudes. Two extra cells
connect the gate output to a persistent parity accumulator. -/
def accumulator (w a b : Nat) (p s : Bool) : Row := fun j =>
  if j=dock w-5 then s else if j=dock w-4 then !p else loaded w a b p true j

theorem start (w a b : Nat) (le : a≤w) (p s : Bool) :
    let x := accumulator w a b p s
    Registers x (dock w) a b ∧ Store x (dock w) p s := by
  obtain ⟨h,u,v⟩ := load w a b le p true
  refine ⟨⟨h.left.copy ?_,h.right.copy ?_,h.apart⟩,?_,?_,?_,?_⟩
  · intro j hj
    unfold leftCell at hj
    unfold accumulator dock
    rw [if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [accumulator,if_neg (by omega),if_neg (by omega)]
  · rw [accumulator,if_pos rfl]
  · rw [accumulator,if_neg (by omega),if_pos rfl]
  · rw [accumulator,if_neg (by omega),if_neg (by omega)]
    exact u
  rw [accumulator,if_neg (by omega),if_neg (by omega)]
  exact v

/-- Each transfer changes the saved parity. The first gate writes
the zero flag. The next two gates use it and the current memory. -/
theorem parity (w a b : Nat) (le : a≤w) (p s : Bool) (i : Nat) (hi : i≤b) :
    let x := accumulator w a b p s
    let t := 2020*i
    let j := dock w+2020*i
    let q := s ^^ decide (i%2=1)
    Registers (run x t) j (a+i) (b-i) ∧ Store (run x t) j p q ∧
    run x (t+1871) (j+1870)=decide (i=b) ∧
    run x (t+1872) (j+1867)=(!q) ∧ run x (t+1872) (j+1868)=false ∧
    run x (t+1872) (j+1869)=(p ^^ decide (i<b)) ∧
    run x (t+1873) (j+1868)=(q ^^ p ^^ decide (i=b)) := by
  obtain ⟨h,u⟩ := start w a b le p s
  have r := h.transfer i hi
  have v := u.accumulate h.right i hi
  have f := v.read r.right
  have z := r.right.write.2.2.2
  have e : decide (b-i=0)=decide (i=b) := decide_eq_decide.mpr (by omega)
  have d : decide (b-i≠0)=decide (i<b) := decide_eq_decide.mpr (by omega)
  rw [e,d] at f
  dsimp only
  rw [run_add _ _ 1871,run_add _ _ 1872,run_add _ _ 1873]
  exact ⟨r,v,z.trans e,f⟩


/-- Remove the right marker. The same row runs indefinitely. -/
def stream (w a : Nat) (p s : Bool) : Row :=
  unlimited (accumulator w a 0 p s) (dock w)

private theorem matchStream (w a b : Nat) (p s : Bool) (j : Int) (lt : j<dock w) :
    accumulator w a b p s j=stream w a p s j := by
  rw [stream,unlimited,if_pos lt]
  simp only [accumulator,loaded,board,clear,
    if_neg (by unfold rightCell;omega : j≠rightCell (dock w) b),
    if_neg (by unfold rightCell;omega : j≠rightCell (dock w) 0)]

private theorem drivingStream (w a : Nat) (le : a≤w) (p s : Bool) :
    Rightmost (shift (stream w a p s) (dock w)) (stock 820) (-1) :=
  upper (start w a 0 le p s).1.right.command (by unfold dock;omega)

/-- The simultaneous growing marker and parity toggle have no bound
on their run length on this one fixed finite modification of stock. -/
theorem running (w a : Nat) (le : a≤w) (p s : Bool) (i : Nat) :
    let z := stream w a p s
    let t := 2020*i
    let j := dock w+2020*i
    let v := s ^^ decide (i%2=1)
    Bank (run z t) (a+i) ∧ Store (run z t) j p v ∧
    run z (t+1873) (j+1868)=(v ^^ p) := by
  have h := (start w a (i+1) le p s).1.right
  have q := drivingStream w a le p s
  have e (t : Nat) (ht : t<2020*(i+1)+1870) (j : Int) (hj : j<dock w+↑t) :
      run (stream w a p s) t j=run (accumulator w a (i+1) p s) t j := by
    have y := h.sameLower q (matchStream _ _ _ _ _) t ht (j-t) (by omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at y
    exact y.symm
  have g := parity w a (i+1) le p s i (by omega)
  have bank := (start w a 0 le p s).1.left.unlimited
    (o:=dock w) (by unfold leftCell dock;omega)
  refine ⟨bank.grow i,?_,?_⟩
  · unfold Store
    rw [e _ (by omega) _ (by omega),e _ (by omega) _ (by omega),
      e _ (by omega) _ (by omega),e _ (by omega) _ (by omega)]
    exact g.2.1
  rw [e _ (by omega) _ (by omega)]
  exact g.2.2.2.2.2.2.trans (by simp)

private theorem firstRay (w a : Nat) (le : a≤w) (p s : Bool) :
    Rightmost (Ruler.frame (stream w a p s) 2020) (stream w a p s) (dock w-5) := by
  have z := (running w a le p s 0).2.1
  have u := (running w a le p s 1).2.1
  simp only [Store,run,Nat.mul_zero,Nat.mul_one,Int.natCast_zero,Int.mul_zero,
    Int.mul_one,Int.add_zero] at z
  obtain ⟨a₀,a₁,a₂,a₃⟩ := z
  obtain ⟨b₀,b₁,b₂,b₃⟩ := u
  have e (j : Int) : Ruler.frame (stream w a p s) 2020 (dock w-j)=
      run (stream w a p s) (2020*1) (dock w+2020*↑(1:Nat)-j) := by
    rw [Ruler.frame,show dock w-j+↑(2020:Nat)=dock w+2020*↑(1:Nat)-j by omega]
  constructor
  · rw [e,b₀,a₀]
    simp
  intro j hj
  by_cases hi : dock w≤j
  · exact unlimited.right _ _ 1 _ hi
  rcases (show j=dock w-4 ∨ j=dock w-3 ∨ j=dock w-2 ∨ j=dock w-1 by omega) with e'|e'|e'|e'
  · rw [e',e,b₁,a₁]
  · rw [e',e,b₂,a₂]
  · rw [e',e,b₃,a₃]
  rw [e']
  have h := (start w a 1 le p s).1.right
  have y := h.sameLower (drivingStream w a le p s) (matchStream _ _ _ _ _) 2020
    (by omega) (dock w-1) (by omega)
  rw [←y,←matchStream w a 1 p s _ (by omega),Ruler.frame,
    show dock w-1+↑(2020:Nat)=dock w+2020*↑(1:Nat)-1 by omega]
  exact (h.step 1 (by omega)).command.trans h.command.symm

/-- The taps are fixed before choosing the incoming magnitude. Every
finite number of bits is available right through the live zero. -/
theorem binary (w a : Nat) (le : a≤w) (p s : Bool) :
    let z := stream w a p s
    ∃ r, Transit.Front.Rays z 2020 r ∧ r 0=dock w-5 ∧
      (∀ k : Nat, leftCell a-1818*↑(2^k:Nat)≤r k ∧ r k<dock w) ∧
      ∀ b : Nat, let x := accumulator w a b p s
        (∀ i≤b, ∀ n, Transit.Front.find z 2020 r 0 0 (digits x r i) n=i%2^n) ∧
        (∀ i k, i+2^k≤b → digits x r (i+2^k) k=(!digits x r i k)) ∧
        run x (2020*b+1871) (dock w+2020*b+1870)=true := by
  obtain ⟨r,v,d⟩ := rays (start w a 0 le p s).1.left (o:=dock w)
    (by unfold leftCell dock;omega)
  refine ⟨r,v,(v 0).unique (firstRay w a le p s),d,?_⟩
  intro b
  have h := (start w a b le p s).1.right
  have u := drivingStream w a le p s
  have e := matchStream w a b p s
  have lo (k : Nat) := (d k).2
  refine ⟨h.decode u e v lo,h.toggle u e v lo,?_⟩
  exact (parity w a b le p s b (by omega)).2.2.1.trans (decide_eq_true rfl)


/-- For a selected n+1 bit memory, one changed cell adds 2^n
modulo 2^(n+1). Earlier taps, both spatial counters, and the
incoming zero detector retain their usual action. -/
theorem increment (w a : Nat) (le : a≤w) (p s : Bool) :
    let z := stream w a p s
    ∃ r, Transit.Front.Rays z 2020 r ∧
      ∀ b i n : Nat, i≤b → 2^n<i →
        let x := accumulator w a b p s
        let y := edit x r i n
        Registers y (dock w+2020*i) (a+i) (b-i) ∧
        (∀ t, Rightmost (Ruler.frame y t) (Ruler.frame (run x (2020*i)) t) (r n+2020*i)) ∧
        ∀ t, i+t≤b →
          Transit.Front.find z 2020 r 0 0 (editedDigits x r i n t) (n+1) =
            (i+t+2^n)%2^(n+1) := by
  obtain ⟨r,v,f,d,_⟩ := binary w a le p s
  refine ⟨r,v,?_⟩
  intro b i n hi lt
  have low := (d n).1
  exact (start w a b le p s).1.addBit (drivingStream w a le p s)
    (matchStream _ _ _ _ _) v f i n hi (by unfold leftCell at *;omega)


/-- A lower bank and two independent countdowns, each with its own
command. The middle of the row is the fixed stream at phase 2^n−C. -/
def triple (w a n b c : Nat) (p s d : Bool) : Row :=
  stack (stream w w p s) (accumulator w w b p s) (dock w) w a n c d

theorem triple.start (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) :
    let x := triple w a n b c p s d
    Registers x (dock w) a b ∧ Registers x (lower w n) a c ∧
    Store x (lower w n) false d := by
  have bank := (DoubleTape.start w w 0 (by omega) p s).1.left.unlimited
    (o:=dock w) (by unfold leftCell dock;omega)
  exact stacked bank (drivingStream w w (by omega) p s)
    (DoubleTape.start w w b (by omega) p s).1.right
    (by unfold leftCell dock;omega) (by unfold lower leftCell;omega) (Nat.le_of_lt lt) d

def remaining (z : Row) (r : Nat → Int) (v : Arithmetic.Tape) (n : Nat) :=
  (2^n-Transit.Front.find z 2020 r 0 0 v n)%2^n

private theorem value (n c i : Nat) (lt : c<2^n) :
    (2^n-((2^n-(c-i))%2^n))%2^n=c-i := by
  by_cases emp : c-i=0
  · simp [emp]
  rw [Nat.mod_eq_of_lt (by omega : 2^n-(c-i)<2^n),
    Nat.sub_sub_self (by omega),Nat.mod_eq_of_lt (by omega)]

/-- A single orbit with two independent live decrement gates. The
second countdown also decrements in the finite binary register, as
read by a decoder fixed independently of the two input values. -/
theorem decrement (w a n : Nat) (p s : Bool) (room : a+9*2^n+9≤w) :
    let z := stream w w p s
    ∃ r, Transit.Front.Rays z 2020 r ∧
      ∀ b c : Nat, c<2^n → ∀ (d : Bool) (i : Nat), i≤b → i≤c →
        let x := triple w a n b c p s d
        let t := 2020*i
        let j := dock w+2020*i
        let l := lower w n+2020*i
        Registers (run x t) j (a+i) (b-i) ∧
        Registers (run x t) l (a+i) (c-i) ∧
        remaining z r (digits x r i) n=c-i ∧
        run x (t+1871) (j+1870)=decide (i=b) ∧
        run x (t+1871) (l+1870)=decide (i=c) ∧
        run x (t+1873) (l+1868)=(d ^^ decide (i%2=1) ^^ decide (i=c)) := by
  obtain ⟨r,v,_,g,_⟩ := binary w w (by omega) p s
  refine ⟨r,v,?_⟩
  intro b c lt d i hi lo
  obtain ⟨u,f,e⟩ := triple.start w a n b c p s d room lt
  have a₁ := u.transfer i hi
  have a₂ := f.transfer i lo
  have st := e.accumulate f.right i lo
  have down := difference (drivingStream w w (by omega) p s)
    (start w w b (by omega) p s).1.right v g a d (Nat.le_of_lt lt) i hi lo
  have zero : decide (c-i=0)=decide (i=c) := decide_eq_decide.mpr (by omega)
  refine ⟨a₁,a₂,?_,?_,?_,?_⟩
  · rw [remaining,triple,down]
    exact value n c i lt
  · rw [run_add]
    exact a₁.right.write.2.2.2.trans (decide_eq_decide.mpr (by omega))
  · rw [run_add]
    exact a₂.right.write.2.2.2.trans zero
  rw [run_add,(st.read a₂.right).2.2.2,zero,Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
