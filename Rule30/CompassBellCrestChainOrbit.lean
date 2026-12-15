import Rule30.CompassBellCrestChainBase

/-!
The extra initial one reaches the mark for the first time in
generation d. Every earlier generation contains the independent
doubling branch. Without the extra one that branch continues alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Aligned (roots children after)
open Plan (Target)

def stage (d : Nat) (b : Bool) (k : Nat) := Aligned.frame (table d) (input d b) k
def traveler (d : Nat) (b : Bool) (k : Nat) :=
  if b then [phase d (min (k+1) (d+1)) (by omega)] else []
def expected (d : Nat) (b : Bool) (k : Nat) :=
  List.replicate (2^k) (zero d)++traveler d b k

private theorem marked (d : Nat) (b : Bool) (k : Nat) :
    (table d).mark∈expected d b k ↔ b=true ∧ d≤k := by
  have e : (table d).mark≠zero d := by
    intro h
    have q : d+1=0 := congrArg Fin.val h
    omega
  have f : (table d).mark=phase d (min (k+1) (d+1)) (by omega) ↔ d≤k := by
    rw [Fin.ext_iff]
    change d+1=min (k+1) (d+1) ↔ _
    omega
  cases b <;> simp [expected,List.mem_replicate,e,traveler,f]
  simpa using f

private theorem doubled (d n : Nat) :
    (List.replicate n (zero d)).flatMap (children (table d) (zero d))=
      List.replicate (n*2) (zero d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,twice,ih,Nat.succ_mul,
      List.replicate_succ,List.replicate_succ]
    rfl

theorem movement (d : Nat) (b : Bool) (k : Nat) (g : k<d ∨ b=false) :
    (expected d b k).flatMap (children (table d) (zero d))=expected d b (k+1) := by
  rw [expected,expected,List.flatMap_append,doubled,Nat.pow_succ]
  cases b with
  | false => rfl
  | true =>
    have l : k<d := g.resolve_right (by decide)
    rw [traveler,traveler,if_pos rfl,if_pos rfl,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,step d _ (by omega) (by omega)]
    have e : min (k+1) (d+1)+1=min (k+1+1) (d+1) := by omega
    simp only [phase,e]

theorem orbit (d : Nat) (b : Bool) (k : Nat) (g : k≤d ∨ b=false) :
    roots (table d) (stage d b k)=expected d b k ∧
    after (table d) (stage d b k)=zero d := by
  induction k with
  | zero =>
    refine ⟨?_,alignedStart d b⟩
    change roots (table d) (input d b)=_
    rw [initial,expected,traveler]
    have f : phase d (min (0+1) (d+1)) (by omega)=phase d 1 (by omega) := Fin.ext (by dsimp [phase];omega)
    rw [f]
    rfl
  | succ k ih =>
    have a : k<d ∨ b=false := g.imp_left (fun h => by omega)
    specialize ih (a.imp_left (fun h => by omega))
    have v : ¬(table d).reports (stage d b k) := by
      rw [Aligned.reports,ih.1,marked]
      rintro ⟨rfl,y⟩
      have := a.resolve_right (by decide)
      omega
    have h := Aligned.advance (table d) (aligned d) _ v
    rw [ih.1,ih.2,movement d b k a] at h
    rw [stage,Aligned.more]
    exact h

theorem hit (d : Nat) : Aligned.First (table d) (input d true) d := by
  constructor
  · intro k l
    change ¬(table d).reports (stage d true k)
    rw [Aligned.reports,(orbit d true k (.inl (by omega))).1,marked]
    omega
  change (table d).reports (stage d true d)
  rw [Aligned.reports,(orbit d true d (.inl (Nat.le_refl _))).1,marked]
  exact ⟨rfl,Nat.le_refl _⟩

theorem quiet (d k : Nat) : ¬(table d).reports (stage d false k) := by
  rw [Aligned.reports,(orbit d false k (.inr rfl)).1,marked]
  simp

theorem silent (d : Nat) :
    ¬Ribbon.trigger.eventually ((Aligned.code (table d)).row (seed d false)) := by
  intro h
  have q := ((Aligned.sim (aligned d)).correct (Aligned.initial (aligned d) (seed d false))).mpr h
  obtain ⟨k,g⟩ := q
  exact quiet d k g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
