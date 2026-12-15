import Rule30.CompassBellApertureSevenSoundPortEscortCompare

/-!
Within a tagged address the physical test is equivalent to exactly
one complete tape, with no assumption that this is a deliberate
Queue launch. Every other parsed tape at that address fails.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock precision)
open Queue.Flare.Focus (age aged location)
open Tide (address command crest pivot spot)
open ForwardLoom.Glass (Covers)
open Pulse (Word)

def reference (c : Clock) (i : Nat) :=
  c.offset (stamp i) (precision (address i) crest)

def Calibrated (c : Clock) (i : Nat) :=
  Signal (c.row (reference c i)) (pivot c i) (duration c i) ∧
    Strip (c.row (reference c i)) (pivot c i)

/-- The eastern part of the test, common to all words at this address.
This hypothesis reads no site at or west of the trigger. -/
def Tagged (c : Clock) (i n : Nat) :=
  ∀z>pivot c i,c.row n z=c.row (reference c i) z

variable {a b c : Clock} {i n e : Nat} {p : Int} {w : Word}

theorem beyond (c : Clock) (i : Nat) :
    c.tap (precision (address i) crest)<endRay c i := by
  rw [length,endRay]
  exact c.decrease _

private theorem leap (c : Clock) (n d k : Nat)
    (h : ∀z≥c.tap k,c.row (n+d) z=c.row n z) :
    c.matchesAt (c.row (n+d)) (c.row n) (k+1)=true := by
  have g := (c.period n d k).mp ((c.band ..).mpr (fun z u _=>h z (by omega)))
  obtain ⟨v,rfl⟩ := g
  have a : v%2≠1 := by
    intro a
    have f := h _ (Int.le_refl _)
    rw [c.stride,decide_eq_true a,Bool.xor_true] at f
    simp at f
  rw [c.period,Nat.pow_succ]
  exact ⟨v/2,by rw [Nat.mul_assoc,show 2*(v/2)=v by omega]⟩

theorem precise (c : Clock) (n m k : Nat)
    (h : ∀z≥c.tap k,c.row n z=c.row m z) :
    c.matchesAt (c.row n) (c.row m) (k+1)=true := by
  rcases Nat.le_total n m with l|l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [c.residue,eq_comm,←c.residue]
    exact leap c n d k (fun z u=>(h z u).symm)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact leap c m d k h

theorem Installed.calibrated (f : Installed b i) (h : Covers a (age b e) p)
    (l : p≤endRay b i) : Calibrated a i := by
  have t : endRay (age b e) i=endRay b i := location ..
  have s : pivot (age b e) i=pivot b i := location ..
  have y := l
  rw [←t] at y
  have q := (placeAt h y).trans s
  have u := (endAt h y).trans t
  unfold Calibrated
  rw [q,show duration a i=duration b i by rw [duration,duration,q,u]]
  have d := span b i
  refine placed f.1 f.2 (by omega) ?_
  intro z r
  rw [h.row _ _ (by omega),aged,←show a.E=e from h.E,reference,a.offset_age]
  exact b.periodic _ _ _ _ (by have := beyond b i;omega)

theorem tag (v : c.E+n=Queue.launch (address i) w) : Tagged c i n := by
  have f : (c.E+reference c i)%2^(address i+1)=2^address i := by
    rw [reference,c.offset_age,stamp,Nat.add_comm]
    rw [show 2^precision (address i) crest*(c.E+1)+Queue.launch (address i) crest=
      Queue.launch (address i) crest+
       2^(address i+1)*(2^179*(c.E+1)) by
        rw [Nat.add_comm,length,show address i+180=address i+1+179 by omega,Nat.pow_add,←Nat.mul_assoc]]
    rw [Nat.add_mul_mod_self_left,Queue.Fast.digit]
  have g (m : Nat) (l : (c.E+m)%2^(address i+1)=2^address i) :
      c.matchesAt (c.row m) (c.row (c.offset (stamp i) (address i+1))) (address i+1)=true :=
    (c.test m (stamp i) (address i+1)).mpr (l.trans (Queue.Fast.digit _ _).symm)
  intro z l
  by_cases u : z≤c.d
  · exact ((c.band ..).mp (g n (by rw [v,Queue.Fast.digit])) z l u).trans
      ((c.band ..).mp (g _ f) z l u).symm
  rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]

theorem Calibrated.exactRead (a : Calibrated c i) (h : Tagged c i n) :
    Sounded c i n ↔ c.parse (c.row n) (address i) crest=true := by
  rw [raw,Clock.parse,Clock.check]
  have s := span c i
  constructor
  · intro y
    rw [length]
    apply precise (k:=address i+179)
    intro z l
    exact a.1.whole y h _ (Nat.le_refl _) z (by change endRay c i≤z at l;omega)
  intro g
  rw [c.band] at g
  refine (placed a.1 a.2 (by omega) ?_).1
  intro z l
  by_cases u : z≤c.d
  · exact g z (by have := beyond c i;omega) u
  rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]

theorem Calibrated.classify (a : Calibrated c i)
    (v : c.E+n=Queue.launch (address i) w) : Sounded c i n ↔ w=crest := by
  rw [a.exactRead (tag v),c.parsed v]
  simp only [true_and]
  exact eq_comm

theorem Calibrated.live (a : Calibrated c i)
    (v : c.E+n=Queue.launch (address i) crest) :
    Strip (run c.x (c.P*n)) (spot c i n) ∧ Sounded c i n := by
  have k := (c.parsed v ..).mpr ⟨rfl,rfl⟩
  rw [Clock.parse,Clock.check,c.band] at k
  have s := span c i
  have p := placed (y:=c.row n) a.1 a.2 (by omega) (by
    intro z l
    by_cases u : z≤c.d
    · exact k z (by have := beyond c i;omega) u
    rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)])
  exact ⟨stripAt _ _ _ p.2,raw.mpr p.1⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
