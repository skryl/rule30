import Rule30.HiddenTileLarchIdle

/-! Ordinary physical reads through the first contact. There are
arbitrarily many intervening raw misses for either input. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Fir (view)

def Trace (r : Nat → Row) (w k : Nat) (b : Bool) :=
  (∀t,arrival r t ↔ t=contact w k b) ∧
  (∀d,d≤epoch k b → Test (aperture r w d) (b && decide (d=epoch k b)))
def Prelude (r : Nat → Row) := ∀u<12965,r u (↑u-1)=base u (-1)
def Follow (r : Nat → Row) (x : Row) :=
  ∀u,view (r (12965+u)) (↑(12965+u:Nat))=frame x u

variable {w k : Nat} {b : Bool} {r : Nat → Row} {x : Row}

theorem follow (x : Row) : Follow (run x) (frame x 12965) := by
  intro u
  funext i
  rw [←Ruler.add,view,frame,Int.add_comm]

theorem endOf (p : Prelude r) (a : Follow r x) (t : Nat) :
    arrival r (12965+t) ↔ Ring x t := by
  have e (u : Nat) : r (12965+u) (↑(12965+u:Nat)-1)=frame x u (-1) :=
    by rw [←a,view,Int.sub_eq_add_neg]
  rw [arrival,e,base.next,Ring]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro v l
    have g := h.2 (12965+v) (by omega)
    rwa [e,base.next] at g
  intro h
  refine ⟨h.1,?_⟩
  intro v l
  by_cases q : v<12965
  · exact p v q
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [e,base.next]
  exact h.2 _ (by omega)

theorem report (l : size≤w) (p : Prelude r) (a : Follow r x)
    (g : Ready x w) (h : Approach x b (trial w (epoch k b))) : Trace r w k b := by
  constructor
  · intro t
    by_cases q : t<12965
    · exact iff_of_false (fun e => e.1 (p t q)) (by unfold contact date;omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
    rw [endOf p a,h.first,contact,date];omega
  intro d e
  rw [aperture,date,a]
  exact g.fire l h e

theorem Fixed.prelude (g : Fixed x w) : Prelude (run x) := by
  intro u l
  have a := g.before u (by omega) (-1) (by omega) (by omega)
  rwa [frame,show (-1:Int)+↑u=↑u-1 by omega] at a

theorem outcome (l : size≤w) (k : Nat) (b : Bool) :
    let x := board w k b
    Test (transmitter x w k) b ∧
    Trace (run x) w k b := by
  have a : 2≤w := by unfold size at l;omega
  have g := (installed w k b).send
  have h := g.1.cross (by omega)
  rw [home] at h
  have u := fixed a k b
  exact ⟨⟨g.2,(Cedar.transcript g.2 0).2.2.2.2.2⟩,
    report l u.prelude (follow _) u.after h⟩

theorem Trace.misses (h : Trace r w k b) (i : Nat) (e : i≤k) :
    ¬Cedar.occupied (Oak.window (aperture r w i)) := by
  have a : i<epoch k b := by unfold epoch;split <;> omega
  rw [(h.2 i (by omega)).2,decide_eq_false (by omega : i≠epoch k b),Bool.and_false]
  simp

theorem Trace.reached (h : Trace r w k b) :
    Cedar.occupied (Oak.window (aperture r w (epoch k b))) ↔ b=true := by
  rw [(h.2 _ (Nat.le_refl _)).2,decide_eq_true rfl,Bool.and_true]

end Rule30.HiddenTile.Larch
