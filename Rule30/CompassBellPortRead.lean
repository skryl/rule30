import Rule30.CompassBellPortShift

/-!
Read one recorded bit, advance to the next ray and keep the current
alignment. The induction works with any lower continuation and any
age divisible by the first period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane
open Ruler (frame)

variable {c : Lane} {y : Row} {t : Nat}

theorem prepare (h : c.Ready) (pre : ∀ i≥c.slot.a, y i=c.x i) (d : c.p ∣ t) :
    ∃ u, c.slot.p ∣ u ∧ (c.view (frame y t)).find=c.slot.view (frame y u) := by
  have l := (slot_range c).2
  have a := observed h (fun i hi => pre i (by omega)) t
  rw [find,a]
  by_cases g : c.grows=true
  · have down : c.slot.a≤c.a-1 := by
      rw [slot,if_pos g]
      split <;> dsimp only [drop] <;> omega
    have p (i : Int) (hi : i≥c.a-1) := pre i (by omega)
    obtain ⟨s,m,e⟩ := pass h g p d
    rw [if_pos g,e,observed h.drop p,slot,if_pos g]
    by_cases f : c.drop.grows=true
    · rw [if_pos f,if_pos f]
      rw [slot,if_pos g,if_pos f] at pre
      exact pass h.drop f pre m
    rw [if_neg f,if_neg f]
    exact ⟨s,m,rfl⟩
  rw [if_neg g,slot,if_neg g]
  exact ⟨t,d,rfl⟩

def grab (d : Lane) := d.find.x (d.find.a-1)
def next (d : Lane) : Lane := ⟨d.find.a-1,d.find.p,d.find.x⟩

theorem grabbed (h : c.Ready) {b : Bool}
    (pre : ∀ i≥(c.put b).a, y i=(c.put b).x i) (d : c.p ∣ t) :
    (c.view (frame y t)).grab=b ∧
      ∃ u, (c.put b).p ∣ u ∧ (c.view (frame y t)).next=(c.put b).view (frame y u) := by
  have e : (c.put b).a=c.slot.a-1 := rfl
  have above (i : Int) (hi : i≥c.slot.a) : y i=c.x i :=
    (pre i (by omega)).trans (c.put_keeps b i hi)
  obtain ⟨u,divi,l⟩ := prepare h above d
  have q := repeat_under (h.put b).1 (fun i hi => (pre i hi).symm)
  refine ⟨?_,u,divi,?_⟩
  · obtain ⟨v,rfl⟩ := divi
    rw [grab,l]
    dsimp only [view]
    exact (q.multiple v (c.slot.a-1) (by omega)).trans
      ((pre _ (by omega)).trans (put_bit c b))
  rw [next,l]
  rfl

def read (d : Lane) : Nat → List Bool
  | 0 => []
  | n+1 => d.grab::d.next.read n

theorem recovered (h : c.Ready) (w : List Bool)
    (pre : ∀ i≥(c.write w).a, y i=(c.write w).x i) (d : c.p ∣ t) {n : Nat}
    (enough : w.length≤n) : ∃ suffix, (c.view (frame y t)).read n=w++suffix := by
  induction w generalizing c t n with
  | nil => exact ⟨_,rfl⟩
  | cons b w ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      rw [write] at pre
      have low := ((c.put b).write_range w).2
      have eq (i : Int) (hi : i≥(c.put b).a) :
          y i=(c.put b).x i := (pre i (by omega)).trans ((c.put b).write_above w i hi)
      obtain ⟨bit,u,g,v⟩ := grabbed h eq d
      obtain ⟨suffix,j⟩ := ih (h.put b) pre g (n:=n) (by simpa using enough)
      exact ⟨suffix,by rw [read,bit,v,j,List.cons_append]⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane
