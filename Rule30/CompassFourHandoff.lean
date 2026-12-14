import Rule30.CompassFourSerialGate

/-!
Nested operations with a shared moving cell. Four lower operations
restore the two lower inputs and complement the third bit. This new
bit is the first input of the next larger operation at that very
tick. It decides whether the adjacent higher register will change.
The construction has no end address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler
open Arithmetic (Tape)

private theorem cover (n r w : Nat) :
    ∃ k<2^w, (n+5*k)%2^w=r%2^w := by
  induction w with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ w ih =>
    obtain ⟨k,l,h⟩ := ih
    have p := Nat.two_pow_pos w
    rw [Nat.pow_succ]
    by_cases e : (n+5*k)/2^w%2=r/2^w%2
    · exact ⟨k,by omega,by rw [Nat.mod_mul,Nat.mod_mul,h,e]⟩
    refine ⟨k+2^w,by omega,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mod_mul,Nat.mod_mul,
      Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ p,h,
      show ((n+5*k)/2^w+5)%2=r/2^w%2 by omega]

variable {x : Row} {i w n : Nat}

/-- All w-bit words, in either representation, occur within each
block of 2^w complete operations, including arbitrarily late blocks. -/
theorem Record.covers (h : Record x i w n) (v : View) (m : Nat) (u : Tape) :
    ∃ k<2^w, ∀ j<w, v.word i (Scan.row x i (m+k)) j=u j := by
  obtain ⟨k,l,e⟩ := cover (n+5*m) (v.compile i u w) w
  rw [Nat.mod_eq_of_lt (v.bound _ _ _)] at e
  refine ⟨k,l,?_⟩
  intro j hj
  rw [(h.row (m+k)).equal v hj,v.periodic i _ w j hj,Nat.mul_add,← Nat.add_assoc,
    e,v.realizes _ _ _ _ hj]

/-- No information in the unrestricted tail is lost, either.
This inverse is a mathematical decoder, not an execution step. -/
theorem Record.reversible (h : Record x i w n) (t : Nat) :
    earlier (frame x t) t=x := by
  by_cases e : earlier (frame x t) t=x
  · exact e
  have p := h.east.after t
  obtain ⟨j,r⟩ := exists_rightmost (r:=53) e fun j hj =>
    (earlier.east p t j (by omega)).trans (h.east j (by omega)).symm
  have a := (front r t).1
  have b := earlier.after p t 0
  rw [Nat.add_zero,earlier] at b
  exact False.elim (a (congrFun b _))

theorem Record.leading (h : Record x i w n) (hw : 0<w) (m : Nat) :
    Rightmost (Scan.row x i (m+1)) (Scan.row x i m) (ray i) := by
  have a := odd i (n+5*m) 0 2
  rw [show 2^0*(2*2+1)=5 by decide,Nat.add_zero,show n+5*m+5=n+5*(m+1) by omega] at a
  have lt : ray (i+w)<ray i := falling (by omega)
  constructor
  · rw [h.row (m+1) _ lt,h.row m _ lt]
    exact a.1
  intro j hj
  have g : ray (i+w)<j := by omega
  rw [h.row (m+1) _ g,h.row m _ g]
  exact a.2 _ hj

/-- A multiple of four lower phases is automatically a launch
at the higher address. Every loaded word reaches one in at most
three complete operations. -/
theorem Record.align (h : Record x i w n) :
    ∃ k<4, ∃ q, Record (Scan.row x i k) i w (4*q) := by
  obtain ⟨k,hk,e⟩ := cover n 0 2
  refine ⟨k,hk,(n+5*k)/4,?_⟩
  rw [show 4*((n+5*k)/4)=n+5*k by omega]
  exact h.row k

theorem Record.promote (h : Record x i w (4*n)) (l : 2≤w) :
    Record x (i+2) (w-2) n := by
  intro j hj
  rw [show i+2+(w-2)=i+w by omega] at hj
  rw [h _ hj,group,group,scaled,show 2^2=4 by decide,Nat.mul_assoc]

theorem nested (x : Row) (i m : Nat) :
    row x i (4*m)=row x (i+2) m := by
  rw [row,row,duration,duration,scaled,show 2^2=4 by decide,← Nat.mul_assoc,
    Nat.mul_right_comm (interval i) 5 4]

/-- The output of the four lower operations is the actual new
selector. The following higher write tests this very bit, without
a reset or a copy. The two choices alternate indefinitely. -/
theorem Record.handoff (h : Record x i w (4*n)) (hw : 5≤w) (m : Nat) :
    let old := Scan.row x i (4*m)
    let now := Scan.row x i (4*(m+1))
    let later := Scan.row x i (4*(m+2))
    let c := (readout x i (4*(m+1))).c
    Rightmost now old (ray (i+2)) ∧
      c=now (ray (i+2)) ∧ c=(readout x (i+2) (m+1)).a ∧
      later (ray (i+3))=(now (ray (i+3)) ^^ (c==(gate parallel (i+2)).select)) := by
  have g := h.promote (by omega)
  have hi : 3≤w-2 := by omega
  have f := congrArg Cells.b (g.physical hi (m+1))
  dsimp only
  rw [h.direct (by omega),g.direct hi,nested,nested,nested]
  exact ⟨g.leading (by omega) m,rfl,rfl,f⟩

/-- The same nested operations coexist at every depth on a
single fixed seed. -/
theorem unlimited (i w : Nat) : Record base i w 0 := by
  intro j _
  rw [group.zero]

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
