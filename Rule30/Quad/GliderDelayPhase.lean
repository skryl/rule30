import Rule30.Quad.GliderDelayReceiver

/-!
A fixed receiver for a given length n, requested weight k and width
B. Before installation invert the quiet clock on B rays. A matching
count loads the requested payload. For any mismatch m in either
direction, the first departure in a blank part of that payload is
at address i, where 2^i is the exact power of two dividing m.
-/
namespace Rule30.Quad.Glider.Delay
open Packet Ruler
open HeadContact (Stops Clear stops_iff)

def target (n k : Nat) := 46*(41*n+k)

/-- Sites strictly below -B may be chosen independently. -/
def prepare (n k B : Nat) (payload rest : Row) : Row := fun j =>
  if j< -(B:Int) then rest j else Courier.rewind ground payload 0 (target n k) j

theorem high (n k B : Nat) (u v : Row) (j : Int) (hj : j≥0) :
    prepare n k B u v j=ground j := by
  rw [prepare,if_neg (by omega),Courier.rewind_high _ _ _ _ _ hj]

theorem programmed (n k B : Nat) (u v : Row) (j : Int) (lo : -(B:Int)≤j) (hi : j<0) :
    frame (prepare n k B u v) (target n k) j=u j := by
  have a : ∀ i≥ -(B:Int), prepare n k B u v i=
      Courier.rewind ground u 0 (target n k) i := by
    intro i he
    rw [prepare,if_neg (by omega)]
  rw [same a _ _ lo,Courier.rewind_low _ _ _ _ _ hi]

theorem upper (n k B r : Nat) (u v : Row) (j : Int) (hi : j≥0) :
    frame (prepare n k B u v) (46*r) j=ground j :=
  (same (high n k B u v) _ _ hi).trans (groundPeriod _ _ hi)

variable {n k i m B : Nat} {u v : Row} {w : List Bool}

/-- The entire selected window appears, with no operation supplied
at the arrival time. -/
theorem load (hit : count w=k) (B : Nat) (u v : Row) (j : Int)
    (lo : -(B:Int)≤j) (hi : j<0) :
    arrive w (prepare w.length k B u v) j=u j := by
  rw [reference _ (high w.length k B u v) w _ hi,
    show elapsed w=target w.length k by rw [elapsed,units,hit,target]]
  exact programmed _ _ _ _ _ _ lo hi

private theorem edge (i m : Nat) :
    Rightmost (frame ground (46*(2^i*(2*m+1)))) ground (-(address i:Int)) := by
  have a := receiver.stop i m
  have p := receiver.pulse (2^i*(2*m+1))
  have h := (stops_iff p (Nat.lt_of_le_of_lt (Nat.zero_le _) (receiver.bounds i).1)).1 a
  have e : receiver.site-↑(receiver.distance i)=-(address i:Int) := ray i
  have pos := positive i
  have z (j : Int) (hj : j<0) : ground j=false := by rw [ground,if_pos hj]
  change Rightmost (receiver.phase (2^i*(2*m+1))) ground _
  constructor
  · rw [←e,h.2,e,z _ (by omega)]
    decide
  intro j hj
  by_cases hi : j≥0
  · exact groundPeriod _ _ hi
  exact (h.1 j (by omega) (by change j<1;omega)).trans (z _ (by omega)).symm

private theorem reflect {x y : Row} {j : Int} {t : Nat}
    (top : ∀ i≥0,x i=y i) (h : Rightmost (frame x t) (frame y t) j) :
    Rightmost x y j := by
  have ne : x≠y := by intro e;rw [e] at h;exact h.1 rfl
  obtain ⟨k,hk⟩ := exists_rightmost (r:=0) ne (fun i hi => top _ (by omega))
  rwa [h.unique (front hk t)]

theorem mismatch (gap : count w=k+2^i*(2*m+1) ∨ k=count w+2^i*(2*m+1))
    (space : address i≤B) (clear : ∀ j, -(address i:Int)≤j → j<0 → u j=false)
    (v : Row) :
    Rightmost (frame (prepare w.length k B u v) (elapsed w)) ground (-(address i:Int)) := by
  let x := prepare w.length k B u v
  let t := target w.length k
  let δ := 46*(2^i*(2*m+1))
  have ready : ∀ j≥ -(address i:Int), frame x t j=ground j := by
    intro j hj
    by_cases c : j<0
    · rw [programmed _ _ _ _ _ _ (by omega) c,clear j hj c,ground,if_pos c]
    exact upper _ _ _ _ _ _ _ (by omega)
  have e : Rightmost (frame ground δ) ground (-(address i:Int)) := edge i m
  rcases gap with up|down
  · have eq : elapsed w=t+δ := by unfold elapsed units t target δ;omega
    rw [eq,add]
    exact ⟨by rw [same ready _ _ (Int.le_refl _)];exact e.1,fun j hj =>
      (same ready _ j (by omega)).trans (e.2 j hj)⟩
  have eq : elapsed w+δ=t := by unfold elapsed units t target δ;omega
  apply reflect (t:=δ) (upper w.length k B (units w) u v)
  unfold elapsed at eq
  rw [←add,eq]
  exact ⟨by rw [ready _ (Int.le_refl _)];exact Ne.symm e.1,fun j hj =>
    (ready j (by omega)).trans (e.2 j hj).symm⟩

end Rule30.Quad.Glider.Delay
