import Rule30.TagRelayApexBeaconLongFrame

/-! Consecutive and sparse detector semantics for a live stream or for finite commands followed by a sufficiently long last read. -/
namespace Rule30.TagRelay.Apex.Beacon.Long
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
set_option Elab.async false

variable {m t k : Nat} {x : Row} {cs : List Command} {i : Nibble} {p : Stream.Program}

theorem frame (g : Ready x (Stream.tape p 0) i) (h : ∀n,Fits m (p n)) (n : Nat) :
    Frame m (run x (Stream.clock p n)) (p n).cost (Stream.state p i n) := by
  have r := Stream.resume g n
  exact h n (y:=Stream.tape p (n+1)) ⟨r.base.trans (Stream.installed p n),r.word⟩

theorem stream (g : Ready x (Stream.tape p 0) i) (h : ∀n,Fits m (p n))
    (dense : Bool) (t : Nat) :
    test m dense x t ↔ ∃n,t=Stream.clock p n+2109 ∧ Stream.state p i n=5 := by
  have v (n s : Nat) (l : s<(p n).cost) :
      test m dense x (Stream.clock p n+s) ↔ Stream.state p i n=5 ∧ s=2109 := by
    have z := (frame g h (n+1)).blank
    rw [Stream.clock,run_add] at z
    rw [shift]
    exact (frame g h n).exact z _ l
  constructor
  · intro q
    obtain ⟨n,l,u⟩ := partition p t
    rw [Stream.clock] at u
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨a,rfl⟩ := (v n s (by omega)).mp q
    exact ⟨n,rfl,a⟩
  rintro ⟨n,rfl,z⟩
  exact (v n _ (frame g h n).after).mpr ⟨z,rfl⟩

theorem finite (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (u : 2109+length m≤13790+63*k) (l : 2918+23*k≤395*m)
    (h : ∀c,c∈cs → Fits m c) (dense : Bool) (t : Nat) :
    test m dense x t ↔ Seen cs i t := by
  induction cs generalizing x i t with
  | nil =>
    rw [Sequence.lay] at g
    rw [last g (ending g u l)]
    simp [Seen,Sequence.size,Sequence.eval,and_comm]
  | cons c cs ih =>
    rw [Sequence.lay] at g
    have d : ∀q,q∈cs → Fits m q := fun q e => h _ (List.mem_cons_of_mem _ e)
    have z := h c List.mem_cons_self g
    have r := c.send g
    by_cases a : t<c.cost
    · rw [origin a]
      apply z.exact _ _ a
      cases cs with
      | nil => exact (ending r u l).blank
      | cons c cs =>
        rw [Sequence.lay] at r
        exact (d c List.mem_cons_self r).blank
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [shift,next z.after]
    exact ih r d _

end Rule30.TagRelay.Apex.Beacon.Long
