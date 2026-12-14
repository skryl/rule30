import Rule30.RotatingOverlap

/-!
Two fixed-tail assertions. A finite patch in front of the 19-cell cycle
gives a single perpetual pair of overlapping banks. Cutting the same
cycle off on its right gives one row with unboundedly many pairs.
At each sufficiently deep tap the *same* pair executes arbitrarily
many bursts of a prescribed length. Its own mode bit written at tick
80 of each burst determines the address schedule of the next burst.
-/
namespace Rule30.Rotor
open Ruler

/-- Eight cells at −4 through 3, zeros to the left, the cycle to the right. -/
def dual (z : Bank) := set (fun i =>
  if i≤0 then false else if i≤3 then true else ground (i-4)) 0 z

theorem dual_init (z : Bank) : observe (dual z) 0=z := set_here _ _ _

theorem dual_tails (z : Bank) (i : Int) : (i< -4 → dual z i=false) ∧
    (3<i → dual z i=ground (i-4)) := by
  constructor <;> intro h <;> rw [dual,outside _ _ _ _ (by omega)]
  · exact if_pos (by omega)
  rw [if_neg (by omega),if_neg (by omega)]

theorem perpetual (z : Bank) (n : Nat) : Linked (dual z) 0 n :=
  ⟨by exact ⟨rfl,rfl,rfl⟩,fun i hi _ => (dual_tails z i).2 hi⟩

/-- At every pair of consecutive visits the sent address changes
exactly when the mode bit is zero. -/
theorem Linked.switch {x : Row} {j : Int} {n k : Nat} (h : Linked x j n) (lt : k<n) :
    (Rotor.sent x j k = Rotor.sent x j (k+1) ↔ x j=true) := by
  rw [h.sent (show k≤n by omega),h.sent (show k+1≤n by omega),
    show decide ((k+1)%2=1) = !decide (k%2=1) by exact Bool.eq_iff_iff.mpr (by simp;omega)]
  cases x j <;> cases x (j-1) <;> cases decide (k%2=1) <;> decide

/-- If the upper bank switches, a low-address transmission occurs
within two rounds. In the receiver that instruction's write reaches
the other data cell and is used by the very next instruction. -/
theorem Linked.forward {x : Row} {j : Int} {n k : Nat} (h : Linked x j n)
    (enough : k+3≤n) (active : x j=false) :
    ∃ r, (r=k ∨ r=k+1) ∧ Rotor.sent x j r=false ∧
      let a := observe (receiver x r) j
      let b := observe (frame (receiver x r) 80) j
      let c := observe (receiver x (r+1)) j
      let d := observe (frame (receiver x (r+1)) 80) j
      let e := observe (receiver x (r+2)) j
      b.low=(!a.low) ∧ b.high=a.high ∧
      c.address=true ∧ c.high=(b.high ^^ b.low) ∧
      d.target=(c.target ^^ c.high) ∧ d.high=(!c.high) ∧ d.low=c.low ∧
      e.high=d.high ∧ e.address=false := by
  have sel : ∃ r, (r=k ∨ r=k+1) ∧ Rotor.sent x j r=false := by
    cases a : Rotor.sent x j k with
    | false => exact ⟨k,.inl rfl,a⟩
    | true =>
      refine ⟨k+1,.inr rfl,?_⟩
      cases b : Rotor.sent x j (k+1) with
      | false => rfl
      | true => have e := (h.switch (by omega : k<n)).mp (a.trans b.symm);simp [active] at e
  obtain ⟨r,hr,s⟩ := sel
  refine ⟨r,hr,s,?_⟩
  have eq (q : Nat) : receiver x q=frame (frame x 4485) (3705*q) := by
    rw [receiver,Nat.add_comm,add]
  obtain ⟨u,t,_⟩ := h.lower
  have low := (h.handoff (by omega : r<n)).1.trans s
  rw [eq] at low
  have claim := u.handoff (by omega : r+2≤n) (t.trans active) low
  simp only [state,writes,add] at claim
  dsimp only
  rw [eq,eq,eq]
  exact claim

def offset (i : Nat) := 195*((14*(tap i-3))%19)

def visit (i m : Nat) := 2^i*m+offset i

def burst (i m : Nat) := frame start (visit i m)

def room (i n : Nat) := 2*(offset i+4485+3705*n)+3 ≤ tap i

def threshold (n : Nat) := 2*(3510+4485+3705*n)+3

theorem enough {i n : Nat} (far : threshold n ≤ i) : room i n := by
  have := depth i
  unfold threshold at far
  unfold room offset
  omega

private theorem aligned {i n : Nat} (h : room i n) {q : Int}
    (hi : q≤atSite i+3+2*↑(4485+3705*n:Nat)) :
    frame start (offset i) q = ground (q-(atSite i+4)) := by
  unfold room at h
  unfold atSite site at hi ⊢
  rw [before (by omega),offset,shifts,ground,pattern,pattern]
  congr 1
  omega

/-- The entire required suffix is aligned at every visit. -/
theorem repeated {i n : Nat} (h : room i n) (m : Nat) :
    Linked (burst i m) (atSite i) n ∧
    burst i m (atSite i) = (!decide (m%2=1)) := by
  have e (q : Int) (lo : atSite i<q) (hi : q≤atSite i+3+2*↑(4485+3705*n:Nat)) :
      burst i m q=ground (q-(atSite i+4)) := by
    rw [burst,visit,intact _ _ _ _ lo,aligned h hi]
  constructor
  · constructor
    · unfold Header
      rw [e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]
      rw [show atSite i+3-(atSite i+4)= -1 by omega,show atSite i+2-(atSite i+4)= -2 by omega,
        show atSite i+1-(atSite i+4)= -3 by omega]
      exact ⟨rfl,rfl,rfl⟩
    intro q lo hi
    rw [e _ (by omega) hi,show atSite i+3+1=atSite i+4 by omega]
  rw [burst,visit,phase,aligned h (by omega),show atSite i-(atSite i+4)= -4 by omega,
    show ground (-4)=true by rfl]
  simp

/-- A single unedited row. The precision and the requested number of
instructions in each burst are quantified after fixing the row. -/
theorem unbounded (d n : Nat) : ∃ i, atSite i< -(d:Int) ∧
    offset i+4485+3705*n < 2^i ∧ ∀ m,
    Linked (burst i m) (atSite i) n ∧ burst i m (atSite i) = (!decide (m%2=1)) := by
  let i := d+threshold n
  have z : threshold n≤i := by unfold i;omega
  refine ⟨i,?_,?_,repeated (enough z)⟩
  · have := depth i
    unfold atSite site
    unfold i at *
    omega
  have := Nat.lt_two_pow_self (n:=i)
  unfold offset
  unfold threshold at z
  omega

/-- The upper high-cell write becomes the lower mode in the next
burst. A high bit means two consecutive addresses agree. -/
theorem reuse_mode {i n : Nat} (far : threshold n≤i) (pos : 0<n) (m : Nat) :
    let p := burst i m
    let q := burst i (m+1)
    let j := atSite i
    frame p 80 j = q j ∧
    (sent q j 0=sent q j 1 ↔ frame p 80 j=true) := by
  obtain ⟨a,b⟩ := repeated (enough far) m
  obtain ⟨c,d⟩ := repeated (enough far) (m+1)
  have e : frame (burst i m) 80 (atSite i) = burst i (m+1) (atSite i) := by
    rw [a.transmit.1,b,d,show decide ((m+1)%2=1) = !decide (m%2=1) by
      exact Bool.eq_iff_iff.mpr (by simp;omega)]
  dsimp only
  rw [e,c.switch pos]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.Rotor
