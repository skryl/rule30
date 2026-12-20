import Rule30.GridRevisitClockRailCap

/-!
An early front reaches an uncapped port. Late fronts still expose
only idle material throughout the end window. The same physical
ending therefore handles every counter value. The carried speed
bit can inhibit even a zero count.
-/
namespace Rule30.Grid.Revisit.ClockRail.Cap
open RingScan (steps steps_add)
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
set_option maxHeartbeats 4500000
set_option maxRecDepth 4600

structure Layout (s n d p r k c : Nat) : Prop where
  edge : s+r+233=n+713*k
  due : r+232=d+15*c+495*k
  room : n+d+232≤s
  stock : c+36≤k
  phase : (p+d)%15=0

structure Line (y : Row) (s n d p i : Nat) (b : Bool) : Prop where
  run : Launch y s n d i b
  initial : ∀a, drop (snapshot y (s+a)) (a+n)=idle p

variable {y : Row} {s n d p r k c i : Nat} {b : Bool}

theorem Layout.early (h : Layout s n d p r k c)
    (g : Line y s n d p i false) (v : i+19≤c) :
    Pulse (close y p r) := by
  have e := h.edge
  have a := h.due
  have u := h.room
  apply pass p (Wide.launch g.run (by omega))
  have b : Wide.count s n d i false+1≤k := by
    simp only [Wide.count,speed,Bool.false_eq_true,if_false]
    omega
  simp only [date,speed,Bool.false_eq_true,if_false]
  omega

theorem Layout.late (h : Layout s n d p r k c)
    (v : c+34≤i ∨ b=true) (t m : Nat) (u : t≤r)
    (l : m≤232) :
    t≤d+date i b ((s+t-m-n)/713) := by
  have a := h.edge
  have z := h.due
  have w := h.stock
  have f := h.room
  have gap : (s+t-m-n)/713+1≤k := by omega
  by_cases q : (s+t-m-n)/713+1=k
  · cases b
    · have r1 := v.resolve_right (by decide)
      simp only [date,speed,Bool.false_eq_true,if_false]
      omega
    simp only [date,speed,if_true]
    omega
  have z1 : (s+t-m-n)/713+2≤k := by omega
  cases b
  · have r1 := v.resolve_right (by decide)
    simp only [date,speed,Bool.false_eq_true,if_false]
    omega
  simp only [date,speed,if_true]
  omega

theorem Layout.clock (h : Layout s n d p r k c)
    (g : Line y s n d p i b) (v : c+34≤i ∨ b=true) (t : Nat) (u : t≤r)
    (j : Int) (l : j≤232) :
    run y t j=idle (p+t) ((-233-↑r+↑t-j)%713).toNat := by
  have a := h.edge
  have f := h.room
  let w := (↑s+↑t-j-↑n).toNat
  have e : run y t j=steps (snapshot y (s+t)) t (t+n+w) := by
    rw [view _ _ _ _ (by unfold w;omega),
      show ↑(s+t:Nat)+↑t-↑(t+n+w:Nat)=j by unfold w;omega]
  have z : ((-233-↑r+↑t-j)%713).toNat=w%713 := by unfold w;omega
  rw [e,z]
  by_cases f0 : t≤d
  · rw [remains (g.initial t) _ _ (by unfold w;omega),Nat.add_sub_cancel_left]
    simp only [idle,Nat.mod_mod]
  have c0 : t-d≤date i b (w/713) := by
    have q := h.late v t j.toNat u (by omega)
    have pos : (s+t-j.toNat-n)/713≤w/713 := by unfold w;omega
    have r1 := Nat.mul_le_mul_left (speed b) pos
    unfold date at *
    omega
  have y0 := (g.run.openEast t).word c0 (w%713) (by omega)
  rw [←steps_add,Nat.add_sub_of_le (by omega),show t+n+713*(w/713)+w%713=t+n+w by omega] at y0
  rw [y0,idle,Nat.mod_mod,←ClockRail.phase (p+t),←ClockRail.phase (t-d),
    show (p+t)%15=(t-d)%15 by have := h.phase;omega]

theorem Layout.silent (h : Layout s n d p r k c)
    (g : Line y s n d p i b) (v : c+34≤i ∨ b=true) :
    ¬Pulse (close y p r) := by
  apply Idle.silent
  exact ⟨by have := h.phase;have := h.due;omega, fun t u j _ l=> h.clock g v t u j l⟩

theorem Layout.test {z j : Nat} (h : Layout s n d p r k (53*z+19))
    (g : Line y s n d p (53*j) b) :
    Pulse (close y p r) ↔ b=false ∧ j≤z := by
  constructor
  · intro a
    cases b
    · exact ⟨rfl,by
        by_cases l : j≤z
        · exact l
        exact False.elim (h.silent g (Or.inl (by omega)) a)⟩
    exact False.elim (h.silent g (Or.inr rfl) a)
  rintro ⟨rfl,v⟩
  exact h.early g (by omega)

end Rule30.Grid.Revisit.ClockRail.Cap
