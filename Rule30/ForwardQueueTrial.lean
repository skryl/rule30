import Rule30.ForwardQueueClock

/-!
A bounded Boolean observer for both ordinary and marked halting.
Before the initial end is seen, every head in the trial comes from
the initial tape. In that case use the same physical pop scan with
no append waits. Once the end is seen, account for every append.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (launch limit skip)
open Pulse (Word)
open CTS (Program Config initial next)

def Wiring.walk (r : Wiring) (s : Sensor) (mark : Option Nat) : Nat → Clock → Bool
  | 0,c => c.report r s mark
  | n+1,c => c.report r s mark || r.walk s mark n (c.next r s)

def Wiring.plain (r : Wiring) := { r with table := fun _ => (0,0) }

def Wiring.trial (r : Wiring) (s : Sensor) (mark : Option Nat) (n : Nat) :=
  match r.scan s n 0 0 with
  | some k => r.walk s mark n (start k)
  | none => r.plain.walk s mark n (start 0)

def Within {p : Program} (mark : Option Nat) (v : Config p) (n : Nat) :=
  ∃ i, i≤n ∧ goal mark (iterateSource next v i)

variable {p : Program} {w : Word} {c : Clock} {v : Config p} {site : Int}

theorem now (m : Option Nat) (v : Config p) : Within m v 0 ↔ goal m v := by
  simp [Within,iterateSource]

theorem onward (m : Option Nat) (v : Config p) (n : Nat) :
    Within m v (n+1) ↔ goal m v ∨ Within m (next v) n := by
  constructor
  · rintro ⟨i,g,f⟩
    cases i with
    | zero => exact .inl f
    | succ i => exact .inr ⟨i,by omega,f⟩
  rintro (f|⟨i,g,f⟩)
  · exact ⟨0,Nat.zero_le _,f⟩
  exact ⟨i+1,by omega,f⟩

theorem Link.walk (h : Link w c v) (a : live p site) (m : Option Nat) (n : Nat) :
    (wire p site).walk (capture p site w) m n c=true ↔ Within m v n := by
  induction n generalizing c v with
  | zero => rw [Wiring.walk,h.detect a,now]
  | succ n ih => rw [Wiring.walk,Bool.or_eq_true,h.detect a,ih (h.advance a),onward]

theorem startup {e j : Nat} {b : Bool} {u : Word}
    (a : live p site) (z : launch 0 w+e=launch j (b::u))
    (m : Option Nat) (tail : Word) :
    let r := (wire p site).plain
    let s := capture p site w
    let c : Clock := ⟨e,j,0⟩
    (c.report r s m=true ↔ goal m (Config.mk (Queue.phase p j) ((b::u)++tail))) ∧
      c.next r s=⟨e+skip j b,j+3,0⟩ := by
  have h : (Clock.mk e j 0).read (wire p site).plain (capture p site w)=some b := peek a z
  dsimp only
  constructor
  · cases m <;> rw [Clock.report,h] <;> simp [goal,CTS.halted,Queue.phase,wire,Wiring.plain]
  rw [Clock.next,h]
  cases b <;> simp [Clock.move,Wiring.plain]

theorem earlier {e j : Nat} {u : Word} (a : live p site)
    (z : launch 0 w+e=launch j u) (m : Option Nat) (tail : Word)
    (n : Nat) (g : n<u.length) :
    (wire p site).plain.walk (capture p site w) m n ⟨e,j,0⟩=true ↔
      Within m (Config.mk (Queue.phase p j) (u++tail)) n := by
  induction n generalizing e j u tail with
  | zero =>
    cases u with
    | nil => contradiction
    | cons b u => rw [Wiring.walk,now];exact (startup a z m tail).1
  | succ n ih =>
    cases u with
    | nil => simp at g
    | cons b u =>
      have k : launch 0 w+(e+skip j b)=launch (j+3) u := by
        rw [←Nat.add_assoc,z,Queue.pop]
      have f : next (Config.mk (Queue.phase p j) ((b::u)++tail)) =
          Config.mk (Queue.phase p (j+3)) (u++(tail++Queue.production p j b)) := by
        have v := Queue.rotation p j
        cases b <;> simp [next,Queue.production] <;> exact Fin.ext v
      obtain ⟨l,r⟩ := startup a z m tail
      rw [Wiring.walk,Bool.or_eq_true,l,r,onward,f,
        ih k (tail++Queue.production p j b) (by simpa using g)]

theorem trial (a : live p site) (w : Word) (m : Option Nat) (n : Nat) :
    (wire p site).trial (capture p site w) m n=true ↔ Within m (initial p w) n := by
  have e : launch 0 w+0=launch 0 w := rfl
  rw [Wiring.trial,scan a e]
  by_cases h : w.length≤n
  · rw [if_pos h]
    exact (begins p w).walk a m n
  rw [if_neg h]
  have u := earlier a e m [] n (by omega)
  have v : Config.mk (Queue.phase p 0) (w++[])=initial p w := by
    simp [initial,Queue.phase]
  rw [v] at u
  exact u

theorem halted (a : live p site) (w : Word) :
    Halts next CTS.halted (initial p w) ↔
      ∃ n, (wire p site).trial (capture p site w) none n=true := by
  constructor
  · rintro ⟨n,g⟩
    exact ⟨n,(trial a w none n).mpr ⟨n,Nat.le_refl _,g⟩⟩
  rintro ⟨n,g⟩
  obtain ⟨i,_,v⟩ := (trial a w none n).mp g
  exact ⟨i,v⟩

theorem marked (p : Plan.Target) (a : live p.prog site) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ n, (wire p.prog site).trial (capture p.prog site w) (some p.mark.val) n=true := by
  constructor
  · rintro ⟨n,u,v⟩
    exact ⟨n,(trial a w _ n).mpr ⟨n,Nat.le_refl _,congrArg Fin.val u,v⟩⟩
  rintro ⟨n,g⟩
  obtain ⟨i,_,u,v⟩ := (trial a w _ n).mp g
  exact ⟨i,Fin.ext u,v⟩

end Rule30.ForwardQueue
