import Rule30.RotatingClock

/-!
Three overlapping banks in one orbit. The high write in burst m is
the address of the middle bank in burst m+1. The low cell of that
bank, after its selective write, is the address used by the last bank.
The same handoff works for either value of either address.
-/
namespace Rule30.Rotor
open Ruler

variable {x y : Row} {j : Int} {n k : Nat}

theorem Linked.middle_clock (h : Linked x j n) {t : Nat} (lt : t≤3705*n) :
    signal (frame x (1755+t)) (j+1) ↔ t%3705=0 := by
  rw [add]
  exact h.middle.1.signal (by omega)

theorem route_clock (z : Bank) (t : Nat) :
    signal (frame (dual z) (1755+t)) 1 ↔ t%3705=0 :=
  (perpetual z (t+1)).middle_clock (by omega)

/-- A complete path on one cycle. The middle address controls the
write at 1835. The low output selects the last destination at 8190. -/
theorem Linked.route (h : Linked x j n) (len : 2≤n) :
    let p := frame x 1755
    let q := frame x 1835
    let r := frame x 8190
    let u := frame x 8270
    p j=x j ∧ p (j-1)=frame x 80 (j-1) ∧
    q (j-1)=(p (j-1) ^^ !p j) ∧ q (j-2)=(p (j-2) ^^ p j) ∧
    r (j-1)=q (j-1) ∧
    u (j-2)=(r (j-2) ^^ !q (j-1)) ∧ u (j-3)=(r (j-3) ^^ q (j-1)) ∧
    u (j-4)=(r (j-4) ^^ (if q (j-1) then r (j-3) else r (j-2))) := by
  obtain ⟨z,a,b⟩ := h.middle
  have e := (z.shrink (show 80≤80+3705*n by omega)).instruction
  have lo := congrArg Bank.low e
  have hi := congrArg Bank.high e
  simp only [observe,Bank.instruction,show j+1-1=j by omega,show j+1-2=j-1 by omega,
    show j+1-3=j-2 by omega,← add,show 1755+80=1835 by rfl] at lo hi
  have d : Rotor.sent x j 1 = frame x 1835 (j-1) := by
    rw [h.sent (show 1≤n by omega),lo,a,b,h.transmit.2]
    cases x j <;> cases x (j-1) <;> decide
  obtain ⟨s,t,l,r⟩ := h.handoff (show 1<n by omega)
  simp only [receiver,d,show 3705*1+4485=8190 by rfl,← add,show 8190+80=8270 by rfl] at s t l r
  exact ⟨a,b,lo,hi,s,l,r,t⟩

/-- For the diagnostic copy one may choose the two middle input cells
independently. A compatible initial row exists because the two-coordinate
map up to time 1755 is triangular. -/
private theorem recover (h : Linked x j n) (eq : ∀ k>j, y k=frame x 1755 k) :
    ∃ p, Linked p j n ∧ ∀ k≥j-1, frame p 1755 k=y k := by
  obtain ⟨p,g,v⟩ := load x (j+1) 1755 2 y
  have right : ∀ k>j, p k=x k := fun k hk => g k (.inr (by omega))
  refine ⟨p,h.copy right,?_⟩
  intro k lo
  by_cases hi : j<k
  · exact (same (a:=j+1) (fun i hi => right i (by omega)) 1755 k (by omega)).trans
      (eq _ hi).symm
  exact v k (by omega) (by omega)

/-- Either value of the middle address is possible with the other
input cells held fixed. The later address is the low output in both
cases. The arriving state still supports the last bank's instruction. -/
theorem Linked.follow (h : Linked x j n) (len : 2≤n)
    (eq : ∀ k>j, y k=frame x 1755 k) :
    Powered (frame y 6435) j 80 ∧
    frame y 6435 (j-1)=frame y 80 (j-1) ∧
    frame y 80 (j-1)=(y (j-1) ^^ !y j) := by
  obtain ⟨p,u,v⟩ := recover h eq
  have mid := same v 80 (j-1) (by omega)
  have last := same v 6435
  rw [← add,show 1755+80=1835 by rfl] at mid
  rw [← add,show 1755+6435=8190 by rfl] at last
  obtain ⟨_,_,l,_,a,_⟩ := u.route len
  have z : Window (frame (frame p 4485) (3705*1)) j 1 :=
    Window.later (k:=1) (u.lower.1.shrink len)
  rw [← add,show 4485+3705*1=8190 by rfl] at z
  have w : Powered (frame y 6435) j 3705 :=
    z.copy (fun k hk => (last k (by omega)).symm)
  refine ⟨w.shrink (by decide),?_,?_⟩
  · exact (last _ (by omega)).symm.trans (a.trans mid)
  rw [← mid,l,v _ (by omega),v _ (by omega)]

/-- Flip only the first address at tick 1755. Both the following
low cell and the second address change, 80 and 6435 ticks later. -/
theorem Linked.reverse (h : Linked x j n) (len : 2≤n) :
    let y := invert (frame x 1755) j
    frame y 80 (j-1)≠frame x 1835 (j-1) ∧
    frame y 6435 (j-1)≠frame x 8190 (j-1) ∧ Powered (frame y 6435) j 80 := by
  have e := invert_right (frame x 1755) j
  obtain ⟨z,a,b⟩ := h.follow len e.2
  obtain ⟨_,_,lo,_,c,_⟩ := h.route len
  have g : frame (invert (frame x 1755) j) 80 (j-1)≠frame x 1835 (j-1) := by
    rw [b,lo]
    simp only [invert,if_neg (show j-1≠j by omega),if_pos rfl]
    cases frame x 1755 j <;> cases frame x 1755 (j-1) <;> decide
  dsimp only
  rw [a,c]
  exact ⟨g,g,z⟩

/-- In the unbounded family the *previous burst's high write*
is the middle address. It chooses a data destination. The resulting
low data bit addresses the final bank. That bank reads the selected
value into its target and toggles only the selected data cell.
All three banks lie on the same eight rays. -/
theorem chain {i n : Nat} (far : threshold n≤i) (len : 2≤n) (m : Nat) :
    let j := atSite i
    let first := frame (burst i m) 80 j
    let x := burst i (m+1)
    let p := frame x 1755
    let q := frame x 1835
    let r := frame x 8190
    let u := frame x 8270
    p j=first ∧ q (j-1)=(p (j-1) ^^ !first) ∧ q (j-2)=(p (j-2) ^^ first) ∧
    r (j-1)=q (j-1) ∧
    u (j-2)=(r (j-2) ^^ !q (j-1)) ∧ u (j-3)=(r (j-3) ^^ q (j-1)) ∧
    u (j-4)=(r (j-4) ^^ (if q (j-1) then r (j-3) else r (j-2))) := by
  have z := (repeated (enough far) (m+1)).1
  have w := (reuse_mode far (by omega) m).1
  obtain ⟨a,_,b,c,d⟩ := z.route len
  dsimp only
  rw [w,← a]
  exact ⟨rfl,b,c,d⟩

end Rule30.Rotor
