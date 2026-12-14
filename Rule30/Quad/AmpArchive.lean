import Rule30.Quad.AmpClock

/-! At epoch m, all records through m are simultaneously armed.
The next four data rays are available at each receiver. The value
written at the second target determines which of these two targets
will be complemented. No intervention occurs in the archive theorem. -/
namespace Rule30.Quad.Amp
open Ruler

def record (w : List Op) (i : Nat) := instr w (level i)
def receiver (w : List Op) (i : Nat) := instr w (level i+1)
def signal (w : List Op) (q : Bool) (i : Nat) := cue w q (level i)

structure Station (x : Row) (j : Int) (q : Bool) (g r : Op) : Prop where
  armed : Armed x j q g
  second : Ready (frame x 8) (j-14) (g.next q) r

variable {x y : Row} {j : Int} {q u v : Bool} {g r : Op} {i m n : Nat} {w : List Op}

theorem Port.copy (h : Port x j q) (e : ∀ k≥j,y k=x k) : Port y j q := by
  obtain ⟨a,b⟩ := h
  exact ⟨a, fun k hk => (b k hk).trans (e _ (by omega)).symm⟩

theorem Ready.copy (h : Ready x j q g) (e : ∀ k≥j-4,y k=x k) : Ready y j q g :=
  ⟨h.port.copy (fun _ a => e _ (by omega)),(e _ (by omega)).trans h.gap,
    (e _ (by omega)).trans h.first,(e _ (by omega)).trans h.echo,
    (e _ (by omega)).trans h.second⟩

theorem Armed.copy (h : Armed x j q g) (e : ∀ k≥j-14,y k=x k) : Armed y j q g :=
  ⟨h.port.copy (fun _ a => e _ (by omega)),fun k hk =>
    (h.data k hk).trans (e _ (by omega)).symm⟩

theorem Station.copy (h : Station x j q g r) (e : ∀ k≥j-18,y k=x k) :
    Station y j q g r :=
  ⟨h.armed.copy (fun _ a => e _ (by omega)),h.second.copy (fun _ a =>
    Ruler.same e _ _ (by omega))⟩

theorem Machine.station (h : Machine x j q w) :
    Station x j q (head w) (head (w.drop 1)) :=
  ⟨h.armed,h.next.armed.ready⟩

theorem active (q : Bool) (w : List Op) (i : Nat) :
    Machine (frame (initial q w) (epoch i)) (slot i) (signal w q i) (w.drop (level i)) :=
  (start q w).run (level i)

theorem archive (q : Bool) (w : List Op) (e : i≤m) :
    Station (frame (initial q w) (epoch m)) (slot i) (signal w q i)
      (record w i) (receiver w i) := by
  have b := (active q w i).station
  rw [List.drop_drop] at b
  apply b.copy
  have a := replay (cap q w).fixed e (epoch i)
  rwa [Nat.sub_add_cancel (epoch_le e)] at a

/-- After the first writes, changing either data ray leaves all four
data rays of the next pair intact at the next launch. -/
private theorem protected_second (h : Armed x j q g)
    (c : Changes (frame x 2) y j u v (j-18)) (k : Int)
    (a : j-18≤k) (b : k<j-14) : frame y 6 k=frame x 8 k := by
  let z : Row := fun i => if j-18≤i then y i else frame x 2 i
  have edit (lo : Int) : Changes (frame x 2) z j u v lo := by
    intro i _ hi
    by_cases d : j-18≤i
    · rw [show z i=y i by simp [z,d],c i d hi]
    rw [show z i=frame x 2 i by simp [z,d],if_neg (by omega),if_neg (by omega),Bool.xor_false]
  have eq : ∀ i≥j-18, y i=z i := by intro i hi;simp [z,hi]
  exact (Ruler.same eq _ _ a).trans (h.data.separate (fun _ _ => rfl) edit k b)

/-- This statement refers to the physical operand y(j−4), whether
unchanged or replaced. In particular, the read does not require a
fresh copy of the incoming command. -/
theorem Station.receive (h : Station x j q g r) (c : Changes (frame x 2) y j u v (j-18)) :
    Ready (frame y 6) (j-14) (y (j-4) ^^ g.z) r := by
  have e : Changes (frame x 2) y j u v (j-14) := fun _ a b => c _ (by omega) b
  have a := h.armed.substitute e
  have eq := (protected_second h.armed c)
  rw [←h.armed.readE e,a.bits.1]
  exact ⟨a,(eq _ (by omega) (by omega)).trans h.second.gap,
    (eq _ (by omega) (by omega)).trans h.second.first,
    (eq _ (by omega) (by omega)).trans h.second.echo,
    (eq _ (by omega) (by omega)).trans h.second.second⟩

theorem Station.handoff (h : Station x j q g r) :
    let p := frame x 2 (j-4) ^^ g.z
    frame x 8 (j-14)=p ∧ frame x 10 (j-16)=(r.d ^^ !p) ∧ frame x 10 (j-18)=(r.e ^^ p) := by
  have e := h.receive (unchanged _ _ _)
  rw [←add] at e
  have a := e.write
  rw [←add,show j-14-2=j-16 by omega,show j-14-4=j-18 by omega] at a
  exact ⟨e.port.bits.1,a⟩

end Rule30.Quad.Amp
