import Rule30.TwoSixValveTrackMove

/-!
A six-site target checks the appended letter and its replacement
sentinel. The one-site window preserves the rest of the log. At
acceptance every new operand position is already available.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)
open Log (address Holds)

def Write (s : Board) (u : Port) (lag d : Nat) (v : Port) :=
  Move s u lag 6 (Log.target d) 3 v

def Listen (s : Board) (u : Port) (z : Line) :=
  Found s (u.width+3) z ∧ z.now+distance z≤u.now

structure Ready (s : Board) (o : Nat) (w : List Nat) (u : Port) : Prop where
  valid : Valid s u
  positive : 0<u.width
  index : u.width=address o w.length
  tape : Holds (s.after u.now) o w
  known : ∃ z, Listen s u z

inductive Pass (s : Board) : Port → List Nat → Port → Prop where
  | nil (u : Port) : Pass s u [] u
  | cons {u v z : Port} {d : Nat} {ds : List Nat} :
      Write s u 0 d v → Pass s v ds z → Pass s u (d::ds) z

variable {s : Board} {u v r : Port} {o j lag d : Nat} {w ds : List Nat} {z y : Line}

theorem Write.unique (a : Write s u lag d v) (b : Write s u lag d r) : v=r :=
  Move.unique a b

theorem Listen.unique (a : Listen s u z) (b : Listen s u y) : z=y := a.1.unique b.1

theorem Ready.write (h : Ready s o w u) (l : d<7) (lag : Nat) :
    ∃ v, Write s u lag d v ∧ Ready s o (w++[d]) v := by
  obtain ⟨v,e⟩ := h.valid.move lag 6 (Log.target d) 3
  obtain ⟨p,k,b,y,x,z,f,t⟩ := e.result h.valid (by decide)
  refine ⟨v,e,p,by omega,?_,?_,?_⟩
  · simp only [k,h.index,List.length_append,List.length_singleton,address]
    omega
  · have g := h.valid.1
    have a : 0<address o w.length := by rw [←h.index];exact h.positive
    have q := Pipe.start_ready g h.tape a
    rw [h.index] at y x
    have m := Pipe.stable g q.lock y
    rw [Nat.add_sub_of_le (by omega)] at m
    refine Scout.append q l (by omega) ?_ m
    rw [Pipe.agree,decide_eq_true_eq]
    exact fun j => x _ j.isLt
  refine ⟨z,?_,?_⟩
  · rw [k];exact f
  unfold launch at t
  omega

theorem Ready.send (h : Ready s o w u) (l : Log.legal ds) :
    ∃ v, Pass s u ds v ∧ Ready s o (w++ds) v := by
  induction ds generalizing u w with
  | nil => exact ⟨_,.nil _,by rw [List.append_nil];exact h⟩
  | cons d ds ih =>
    obtain ⟨e,f⟩ := Log.legal_cons.mp l
    obtain ⟨v,x,y⟩ := h.write e 0
    obtain ⟨z,t,a⟩ := ih y f
    rw [List.append_assoc,List.singleton_append] at a
    exact ⟨z,.cons x t,a⟩

theorem Pass.unique (a : Pass s u ds v) (b : Pass s u ds r) : v=r := by
  induction a with
  | nil => cases b;rfl
  | cons x _ ih =>
    cases b with
    | cons g y =>
      rw [←x.unique g] at y
      exact ih y

end Rule30.Two.Six.Valve.Track
