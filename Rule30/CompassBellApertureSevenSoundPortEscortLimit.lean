import Rule30.CompassBellApertureSevenSoundPortEscortSend

/-!
The complete test leaves exactly one residue class of ages at
a tagged aperture. A genuine full parse there has a unique age.
Spurious full parses at other addresses and raw replays at the
same address are separate obstructions.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock precision)
open Tide (address command crest pivot spot)
open Pulse (Word)
open Ruler (frame)

variable {c : Clock} {i n m : Nat} {p : Plan.Target} {w : Word}

theorem small (i : Nat) : stamp i<2^precision (address i) crest := by
  apply Nat.lt_of_le_of_lt (Queue.range (address i) crest).2
  rw [show precision (address i) crest=Queue.limit (address i) crest+3 by
    unfold precision Queue.limit;omega,Nat.pow_add]
  have := Nat.two_pow_pos (Queue.limit (address i) crest)
  omega

theorem Calibrated.rawAges (f : Calibrated c i) (n : Nat) :
    Tagged c i n ∧ Sounded c i n ↔
      (c.E+n)%2^precision (address i) crest=stamp i := by
  have e : c.parse (c.row n) (address i) crest=true ↔
      (c.E+n)%2^precision (address i) crest=stamp i := by
    rw [Clock.parse,c.test,show Queue.launch (address i) crest=stamp i from rfl,
      Nat.mod_eq_of_lt (small i)]
  rw [←e]
  constructor
  · exact fun h=>(f.exactRead h.1).mp h.2
  intro h
  have v : Tagged c i n := by
    intro z l
    by_cases u : z≤c.d
    · rw [Clock.parse,Clock.check,c.band] at h
      exact h z (by have := beyond c i;have := spaceFor c i;omega) u
    rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]
  exact ⟨v,(f.exactRead v).mpr h⟩

theorem Calibrated.earliest (f : Calibrated c i) (v : c.E+n=stamp i) :
    ∀m,Tagged c i m ∧ Sounded c i m ↔
      ∃k,m=n+2^precision (address i) crest*k := by
  intro m
  rw [f.rawAges]
  constructor
  · intro z
    have h := Nat.mod_add_div (c.E+m) (2^precision (address i) crest)
    rw [z,←v] at h
    exact ⟨_,Nat.add_left_cancel (h.symm.trans (Nat.add_assoc ..))⟩
  rintro ⟨k,rfl⟩
  rw [←Nat.add_assoc,Nat.add_mul_mod_self_left,v,Nat.mod_eq_of_lt (small _)]

def FalseReport (c : Clock) (s : List Nat) (i n : Nat) :=
  Tagged c i n ∧ Sounded c i n ∧ Ring (run c.x (c.P*n)) (spot c i n) ∧
    (∀k,¬Chorus.Route c s k n)

namespace Source

theorem falseOf (g : installed p w c) (f : Equipped c i)
    (e : c.E+n=stamp i) (l : n≠age p w i) :
    FalseReport c (Tide.Source.rules p w) i n :=
  ⟨tag e,(f.fixed.live e).2,(f.single e).read.mpr rfl,
    fun k r=>l (Tide.Source.misplaced g (i:=i) (u:=crest) e k r).2.1⟩

theorem provision (c : Clock) (B j : Nat) (l : c.E+B<j) :
    ∃n>B,c.E+n=stamp (2*j) := by
  have y : c.E+B<stamp (2*j) := by
    rw [stamp,Queue.formula,Nat.mul_succ]
    have b := Nat.lt_two_pow_self (n:=address (2*j))
    have g : j≤address (2*j) := by unfold address command;omega
    omega
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show c.E≤stamp (2*j) by omega)
  exact ⟨n,by omega,e.symm⟩

theorem missed (g : installed p w c) (f : Equipped c i) (e : c.E+n=stamp i)
    (l : ¬Report c (Tide.Source.rules p w) i n) :
    FalseReport c (Tide.Source.rules p w) i n := by
  refine ⟨tag e,(f.fixed.live e).2,(f.single e).read.mpr rfl,?_⟩
  intro k r
  obtain ⟨_,a,t⟩ := Tide.Source.misplaced g (i:=i) (u:=crest) e k r
  have x : tape p w i≠[] := by change tape p w i=crest at t;rw [t];exact List.cons_ne_nil _ _
  apply l
  refine ⟨?_,(f.single e).read.mpr rfl⟩
  rw [a];exact g.atTime x

theorem offRoute (p : Plan.Target) (w : Word) (B : Nat) :
    ∃i>B,∃n>B,(board p w).E+n=stamp (2*i) ∧
      FalseReport (board p w) (rules p w) (2*i) n := by
  let j := (board p w).E+B+1
  obtain ⟨n,b,e⟩ := provision (board p w) B j (by unfold j;omega)
  by_cases d : Report (board p w) (rules p w) (2*j) n
  · obtain ⟨m,u,t⟩ := provision (board p w) B (j+1) (by unfold j;omega)
    refine ⟨j+1,by unfold j;omega,m,u,t,missed (ready p w) (Escort.unlimited _ _ _) t ?_⟩
    intro x
    have := (distinct p w d x).1
    omega
  exact ⟨j,by unfold j;omega,n,b,e,missed (ready p w) (Escort.unlimited _ _ _) e d⟩

end Source
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
