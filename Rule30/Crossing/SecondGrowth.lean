import Rule30.Crossing.SecondWord

/-!
One fixed periodic left program supplies fresh pairs forever.
On a single orbit every sampled array grows by one address. A
diagnostic flip of the first late result changes the entire array,
including the values later written on newly reached rays.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Stream
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)

def field := Tape.field (command true true)
def initial (v : Bool) : Row := fun i =>
  if i<0 then field i else (Switch.packet true v).testBit i.toNat

def Active (x : Row) (v : Bool) := Same x field 0 ∧ Switch.bank x true v

def alternate (v : Bool) (k : Nat) := if k%2=0 then v else !v

variable {x : Row} {v : Bool}

theorem init (v : Bool) : Active (initial v) v := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [initial,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem blank (v : Bool) (i : Int) (hi : 5<i) : initial v i = false := by
  rw [initial,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet true v < 2^6 by cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem fixed :
    ∃ start period : Nat, 0 < period ∧
      ∀ v : Bool,
        (∀ i : Int, i ≤ -(start:Int) →
          initial v (i-period) = initial v i ∧ initial v i = field i) ∧
        (∀ i : Int, 5 < i → initial v i = false) := by
  obtain ⟨s,p,lo,h,_,e⟩ := Tape.finite (safe true true) (by decide)
  change 80 ≤ s at lo
  refine ⟨s,p,h,fun v => ⟨?_,blank v⟩⟩
  intro j hj
  rw [initial,initial,if_pos (by omega),if_pos (by omega)]
  exact ⟨e j hj,rfl⟩

theorem Active.given (h : Active x v) :
    (command true true).Present x ∧ Same ((command true true).turn x) field 0 :=
  Tape.supplied (safe true true) (by decide) h.1

theorem Active.first (h : Active x v) : Mark (dest x 15) false false true v :=
  arrived h.given.1 h.2

theorem Active.late (h : Active x v) : Switch.bank (dest x 23) false v := by
  have z := h.first.next
  rw [second,dest,Connect.local_eq,← combine] at z
  simpa using z

theorem Active.write (h : Active x v) (m : Bool) :
    Active (out x clean (false,m)) (!(v ^^ m)) := by
  obtain ⟨p,q⟩ := h.given
  have t := (both p h.2 clean (false,m)).2.2
  have z : dispatch (earlier (true,v) (true,true) clean)
      (later (true,v) (earlier (true,v) (true,true) clean) (false,m)) =
      (true,!(v ^^ m)) := by cases v <;> cases m <;> decide
  rw [z] at t
  exact ⟨fun j hj => (restored p h.2 clean (false,m) j hj).trans (q j hj),t⟩

theorem Active.step (h : Active x v) : Active (stage x 1) (!v) := by
  have z := h.write false
  rw [show out x clean (false,false)=stage x 1 from none x,Bool.xor_false] at z
  exact z

theorem Active.all (h : Active x v) (k : Nat) : Active (stage x k) (alternate v k) := by
  induction k with
  | zero => rw [zero];exact h
  | succ k ih =>
    have e : alternate v (k+1) = !(alternate v k) := by
      unfold alternate
      split <;> split <;> first | rfl | omega | simp
    rw [e,stage_add]
    exact ih.step

theorem even (i : Nat) : slot i % 2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [slot,gap,span,show 6+80*(slot i+1) = 5+80*(slot i+1)+1 by omega,
      Nat.pow_succ]
    omega

theorem growing (v : Bool) {i n : Nat} (le : i ≤ n) :
    let x := initial v
    Switch.bank (view x n i 0) true true ∧
    Switch.bank (view x n i 15) false false ∧
    view x n i 18 12 = v ∧
    Switch.bank (view x n i 23) false v := by
  have h := (init v).all (slot i)
  rw [alternate,if_pos (even i)] at h
  have p := loaded h.given.1
  have q := h.first.packet
  have z := h.late
  have r := h.first.control
  have p0 (x : Row) : preload x = dest x 0 := by
    funext j;simp [preload,dest,front,run,atSite]
  rw [p0,←at_round] at p
  rw [←at_round] at q z r
  rw [advance] at r
  refine ⟨?_,?_,(timing _ (blank v) le _ _ (by decide)).trans r,?_⟩
  · intro j hj
    rw [timing _ (blank v) le _ _ (by omega)]
    exact p j hj
  · intro j hj
    rw [timing _ (blank v) le _ _ (by omega)]
    exact q j hj
  intro j hj
  rw [timing _ (blank v) le _ _ (by omega)]
  exact z j hj

/-- Row 23 in the moving frame, with just its single high output
changed. This corresponds to physical position -7. -/
def flipped (v : Bool) := tap (front (initial v) 23) (-30) true

theorem actual (v : Bool) (j : Int) :
    flipped v j =
      (run (initial v) 23 (j+23) ^^ decide (j+23 = (-7:Int))) := by
  simp [flipped,tap,front,show j+23=(-7:Int) ↔ j= -30 by omega]

theorem upper (v : Bool) (j : Int) (hi : 5 < j) : flipped v j = false := by
  have h := Cascade.ahead (initial v) 5 (blank v) 23 (5-j) (by omega)
  rw [Cascade.frame,show 5+↑(23:Nat)-(5-j)=j+23 by omega] at h
  simp [actual,h,show j+23≠(-7:Int) by omega]

private theorem start_edit (v : Bool) :
    again (initial v) clean (false,true) = atSite (flipped v) (-34) := by
  have e : second (wrote (initial v) clean) = dest (initial v) 23 := by
    rw [first_ordinary,second,dest,Connect.local_eq,← combine];rfl
  funext j
  simp [again,e,Double.change,dest,flipped,tap,atSite,
    show (-34:Int)+j=(-30:Int) ↔ j=4 by omega]

private theorem after_edit (v : Bool) (k : Nat) :
    dest (stage (out (initial v) clean (false,true)) k) 23 =
      atSite (front (flipped v) (50*(k+1))) (-80*(k+1:Int)-34) := by
  rw [dest,stage,out,finish,start_edit,Connect.local_eq,Connect.local_eq,
    Connect.local_eq,←combine,←combine]
  funext j
  simp only [atSite]
  rw [Connect.local_eq,atSite,show 27+(50*k+23)=50*(k+1) by omega]
  congr 1;omega

/-- All sampled late values remain reversed, including on the
arbitrarily many addresses reached after the one intervention. -/
theorem propagates (v : Bool) {i n : Nat} (le : i ≤ n) :
    Switch.bank (view (flipped v) n i 0) false (!v) := by
  have z : Switch.bank (view (flipped v) i i 0) false (!v) := by
    by_cases h : slot i=0
    · have p := ((init v).given).1
      have q := (both p (init v).2 clean (false,true)).2.1
      rw [start_edit] at q
      have zeroF (y : Row) : front y 0 = y := by funext j;simp [front,run]
      rw [view,sweep,ray,h,show 50*0+0=0 by decide,zeroF]
      simpa [earlier,later,clean] using q
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    have q := ((init v).write true).all k
    have kp : k%2≠0 := by have := even i;omega
    rw [alternate,if_neg kp] at q
    have e := q.late
    rw [after_edit] at e
    simpa [view,sweep,ray,hk] using e
  intro j hj
  rw [timing _ (upper v) le _ _ (by omega)]
  exact z j hj

end Rule30.PhaseReader.Memory.Route.Waves.Stream
