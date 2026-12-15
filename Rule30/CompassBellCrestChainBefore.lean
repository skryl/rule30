import Rule30.CompassBellCrestChainTape

/-!
Convert generation numbers to the number of actual CTS commands
read. This also records the absence of any earlier marked command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Plan (Target)
open Pulse (Word)
open CTS (Config next initial)
open Aligned (colours)

def startAt (d : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => startAt d b k+(queue d b k).tape.length

def observed (d : Nat) (b : Bool) (j : Nat) := iterateSource next (CTS.initial (table d).prog (seed d b)) j

theorem plus {p : Target} (s : Config p.prog) (i j : Nat) :
    iterateSource next s (i+j)=iterateSource next (iterateSource next s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem arrival (d : Nat) (b : Bool) (k : Nat) :
    observed d b (startAt d b k)=queue d b k := by
  induction k with
  | zero => exact (initialQueue d b).symm
  | succ k ih =>
    rw [observed,startAt,plus (p:=table d),show iterateSource next _ (startAt d b k)=_ from ih]
    have h := ((table d).pass_spec (stage d b k)).1
    conv => rhs;rw [queue,stage,Aligned.more]
    exact h

theorem past (d k : Nat) (e : k≤d) (j : Nat) (h : j<startAt d true k) :
    ¬(table d).marked (observed d true j) := by
  induction k generalizing j with
  | zero => rw [startAt] at h;omega
  | succ k ih =>
    by_cases l : j<startAt d true k
    · exact ih (by omega) _ l
    rw [startAt] at h
    rw [show j=startAt d true k+(j-startAt d true k) by omega,observed,plus (p:=table d),
      show iterateSource next _ (startAt d true k)=_ from arrival d true k]
    intro g
    have u : (table d).during (queue d true k) (queue d true k).tape.length :=
      ⟨_,by omega,g⟩
    exact (hit d).1 _ e (((table d).pass_spec (stage d true k)).2.mpr u)

theorem length (d k : Nat) (h : k+1≤d) :
    startAt d true (k+1)=(2^(k+1)+k-1)*(d+2) := by
  induction k with
  | zero =>
    rw [startAt,startAt,initialQueue]
    change 0+(seed d true).length=1*(d+2)
    rw [size,Nat.zero_add,Nat.one_mul]
  | succ k ih =>
    rw [startAt,ih (by omega),liveCount d k (by omega),←Nat.add_mul]
    have a : 0<2^(k+1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ 2 (k+1)]
    congr 1
    omega

def First (p : Target) (s : Config p.prog) (j : Nat) :=
  (∀ i<j, ¬p.marked (iterateSource next s i)) ∧ p.marked (iterateSource next s j)

theorem last (p : Target) (q : p.Phase) (u v : Word)
    (h : p.mark∉colours p q u) (e : Aligned.shift p q u.length=p.mark) :
    First p ⟨q,u++(true::v)⟩ u.length := by
  induction u generalizing q v with
  | nil =>
    rw [List.length_nil,Aligned.still p q 0 (Nat.zero_mod _)] at e
    exact ⟨fun _ l => by simp at l,⟨e,rfl⟩⟩
  | cons b u ih =>
    rw [List.length_cons,Aligned.increment] at e
    have a : p.mark∉colours p (p.inc q) u := by
      intro m
      cases b
      · exact h m
      exact h (List.mem_cons.mpr (.inr m))
    have r := ih (p.inc q) (v++p.emit q b) a e
    have t : next (p:=p.prog) ⟨q,(b::u)++(true::v)⟩=
        ⟨p.inc q,u++(true::(v++p.emit q b))⟩ := by
      cases b <;> simp [next,Target.emit,Target.inc,List.append_assoc]
    rw [First,List.length_cons,iterateSource,t]
    refine ⟨?_,r.2⟩
    rintro (_|i) l
    · rintro ⟨f,g⟩
      have z : b=true := Option.some.inj g
      subst b
      exact h (List.mem_cons.mpr (.inl f.symm))
    rw [iterateSource,t]
    exact r.1 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
