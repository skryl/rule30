import Rule30.TagRelayApexLoss
import Rule30.TagRelayApexBeaconLongWord

/-! The very fault that erases the original delivery makes another
unique signature, 0011001, beginning five ticks earlier. Both kinds
of report finish at the same time and can use the same high probes. -/
namespace Rule30.TagRelay.Apex.Loss.Detect
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Fixed (tone baseline)
open Rotor.Front.Pair.Compass (bit)
set_option maxRecDepth 5000
set_option maxHeartbeats 12000000
set_option Elab.async false

def signature (s : Nat → Bool) (t : Nat) :=
  !s t && !s (t+1) && s (t+2) && s (t+3) && !s (t+4) && !s (t+5) && s (t+6)

private theorem same {s u : Nat → Bool} {t r : Nat}
    (e : ∀j : Nat,j≤6 → s (t+j)=u (r+j)) : signature s t=signature u r := by
  unfold signature
  have a : s t=u r := e 0 (by decide)
  rw [a,e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),e 5 (by decide),e 6 (by decide)]

private theorem silent (t : Nat) : signature baseline t=false := by
  have a : ∀k : Fin 763,signature baseline k.val=false := by decide +kernel
  by_cases h : t<763
  · exact a ⟨t,h⟩
  let r := 662+(t-662)%101
  refine (same (r:=r) ?_).trans (a ⟨r,by unfold r;omega⟩)
  intro j _
  unfold r
  rw [baseline,baseline,if_neg (by omega),if_neg (by omega)]
  exact bit.same (by omega)

theorem absent (i : Nibble) (t : Nat) : signature (tone i) t=false := by
  by_cases h : i=5 ∧ 2109≤t ∧ t≤2115
  · obtain ⟨rfl,_,_⟩ := h
    have a : ∀k : Fin 7,signature (tone 5) (2109+k.val)=false := by decide +kernel
    have b := a ⟨t-2109,by omega⟩
    dsimp only at b
    rwa [show 2109+(t-2109)=t by omega] at b
  refine (same ?_).trans (silent t)
  intro j l
  rw [tone,if_neg (by rintro ⟨p,q⟩;exact h ⟨p,by omega,by omega⟩)]

theorem unique (t : Nat) : signature missed t=true ↔ t=2104 := by
  by_cases w : t+6<2066 ∨ 2162≤t
  · have h : signature missed t=signature baseline t := by
      apply same
      intro j l
      rw [missed,if_neg (by omega)]
    rw [h,silent]
    simp [show t≠2104 by omega]
  have q : ∀r : Fin 102,signature missed (2060+r.val)=true ↔ 2060+r.val=2104 :=
    by decide +kernel
  have v := q ⟨t-2060,by omega⟩
  dsimp only at v
  rwa [show 2060+(t-2060)=t by omega] at v

def shift (hit : Bool) := if hit then 5 else 0
def probe (hit : Bool) (k : Nat) := shift hit + Beacon.Long.probe k
def length (m : Nat) (hit : Bool) := shift hit + Beacon.Long.length m
def word (hit : Bool) (j : Nat) := if hit then missed (2104+j) else Beacon.word j

/-- The only samples are at the fixed sensor. The selector describes
the pattern sought. It is independent of the actual faults. -/
def test (m : Nat) (dense hit : Bool) (v : Nat → Row) (t : Nat) :=
  ∀j,j<length m hit → (dense=true ∨ j≤6 ∨ ∃k,k<m ∧ j=probe hit k) →
    v (t+j) sensor=word hit j

variable {m t s L d base : Nat} {v : Nat → Row} {dense hit e : Bool} {i : Nibble}

theorem ordinary (m : Nat) (dense : Bool) (x : Row) (t : Nat) :
    test m dense false (run x) t ↔ Beacon.Long.test m dense x t := by
  simp only [test,Beacon.Long.test,probe,length,shift,word,Bool.false_eq_true,if_false,Nat.zero_add]

theorem high (hit : Bool) (k : Nat) :
    395*k+417≤Beacon.Long.probe k ∧ Beacon.Long.probe k≤395*k+423 ∧ word hit (probe hit k)=true := by
  obtain ⟨a,b,c⟩ := Beacon.Long.high k
  refine ⟨a,b,?_⟩
  cases hit
  · simpa [word,probe,shift] using c
  rw [word,if_pos rfl,probe,show shift true=5 by rfl,
      show 2104+(5+Beacon.Long.probe k)=2109+Beacon.Long.probe k by omega,missed,if_neg (by omega)]
  rwa [Beacon.word,tone,if_neg (by omega)] at c

theorem cover (hit : Bool) (s : Nat) (l : 1≤s) (u : s≤395*m) :
    ∃k,k<m ∧ s+22≤probe hit k ∧ probe hit k≤s+422 := by
  cases hit with
  | false => simpa [shift,probe] using Beacon.Long.cover s l u
  | true =>
    by_cases p : 5<s
    · obtain ⟨k,a,b,c⟩ := Beacon.Long.cover (m:=m) (s-5) (by omega) (by omega)
      refine ⟨k,a,?_⟩
      rw [probe,show shift true=5 by rfl]
      omega
    refine ⟨0,by omega,?_⟩
    rw [show probe true 0=422 by decide +kernel]
    omega

theorem gap (g : test m dense hit v t) (l : t<s) (u : s≤t+395*m)
    (h : ∀j,22≤j → j≤422 → v (s+j) sensor=false) : False := by
  obtain ⟨q,a,b,c⟩ := cover (m:=m) hit (s-t) (by omega) (by omega)
  have k := high hit q
  have z : probe hit q<length m hit := by unfold probe length Beacon.Long.length;omega
  have p := (g _ z (Or.inr (Or.inr ⟨_,a,rfl⟩))).trans k.2.2
  rw [show t+probe hit q=s+(t+probe hit q-s) by omega,h _ (by omega) (by omega)] at p
  contradiction

theorem front (g : test m dense hit v t) (b : Nat → Bool) (s : Nat)
    (h : ∀j,j≤6 → v (t+j) sensor=b (s+j)) :
    (if hit then signature b s else Fixed.signature b s)=true := by
  have a (j : Nat) (l : j≤6) : b (s+j)=word hit j :=
    (h _ l).symm.trans (g _ (by unfold length Beacon.Long.length;omega) (Or.inr (Or.inl l)))
  have u : b s=word hit 0 := a 0 (by decide)
  cases hit <;> simp only [signature,Fixed.signature,u,a 1 (by decide),a 2 (by decide),
    a 3 (by decide),a 4 (by decide),a 5 (by decide),a 6 (by decide)] <;> decide +kernel

theorem exactly
    (a : 2109+Beacon.Long.length m≤d+1) (_b : d<L) (c : L+5≤d+395*m)
    (h : ∀r,r≤d → v (base+r) sensor=(if i=5 ∧ e=true then missed r else tone i r))
    (z : ∀j,22≤j → j≤422 → v (base+L+j) sensor=false) (u : t<L) :
    test m dense hit v (base+t) ↔ i=5 ∧ e=hit ∧ t=(if hit then 2104 else 2109) := by
  constructor
  · intro g
    by_cases l : t+6≤d
    · by_cases p : i=5 ∧ e=true
      · have m0 := front g missed t (by
          intro j q
          rw [Nat.add_assoc,h _ (by omega),if_pos p])
        cases hit with
        | false => exact False.elim (Loss.absent _ m0)
        | true => exact ⟨p.1,p.2,(unique _).mp m0⟩
      have m0 := front g (tone i) t (by
        intro j q
        rw [Nat.add_assoc,h _ (by omega),if_neg p])
      cases hit with
      | true => rw [if_pos rfl,absent] at m0;contradiction
      | false =>
        obtain ⟨r,w⟩ := (Fixed.unique _ _).mp m0
        exact ⟨r,by cases f : e; rfl; exact False.elim (p ⟨r,f⟩),w⟩
    exact False.elim (gap g (by omega) (by omega) z)
  rintro ⟨rfl,rfl,rfl⟩ j k _
  cases e <;> simp only [length,shift,if_true,Bool.false_eq_true,if_false] at k ⊢ <;>
    rw [Nat.add_assoc,h _ (by omega)] <;> simp [word,Beacon.word]

/-- One rolling detector. The two alternatives share their final sample.
There is no schedule, selector, or fault bit supplied to this station. -/
def report (m : Nat) (dense : Bool) (v : Nat → Row) (t : Nat) :=
  test m dense true v t ∨ test m dense false v (t+5)

theorem report_iff (dates : Nat → Nat) (send : Nat → Prop) (fault : Nat → Bool)
    (h : ∀hit s,test m dense hit v s ↔
      ∃n,s=dates n+(if hit then 2104 else 2109) ∧ send n ∧ fault n=hit) (t : Nat) :
    report m dense v t ↔ ∃n,t=dates n+2104 ∧ send n := by
  rw [report,h,h]
  simp only [if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro (⟨n,a,b,_⟩ | ⟨n,a,b,_⟩) <;> exact ⟨n,by omega,b⟩
  rintro ⟨n,a,b⟩
  cases p : fault n with
  | true => exact Or.inl ⟨n,a,b,p⟩
  | false => exact Or.inr ⟨n,by omega,b,p⟩

end Rule30.TagRelay.Apex.Loss.Detect
