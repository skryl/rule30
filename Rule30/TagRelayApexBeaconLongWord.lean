import Rule30.TagRelayApexBeaconFinite

/-! A family of stationary alarms for longer turns. One predetermined high every 395 ticks excludes arbitrary boundary gaps up to 395 times the number of extra samples. Every seven consecutive stock samples include a high. -/
namespace Rule30.TagRelay.Apex.Beacon.Long
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
set_option Elab.async false

open Rotor.Front.Pair.Compass (bit)

def block (k : Nat) := 395*k+417
def pick (n : Nat) :=
  if baseline (2109+n) then 0 else if baseline (2109+n+1) then 1
  else if baseline (2109+n+2) then 2 else if baseline (2109+n+3) then 3
  else if baseline (2109+n+4) then 4 else if baseline (2109+n+5) then 5 else 6

def probe (k : Nat) := block k+pick (block k%101)
def length (m : Nat) := 395*m+29
def test (m : Nat) (dense : Bool) (x : Row) (t : Nat) :=
  ∀j,j<length m → (dense=true ∨ j≤6 ∨ ∃k,k<m ∧ j=probe k) →
    run x (t+j) sensor=word j

variable {x : Row} {t s k m : Nat} {dense : Bool}

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

private theorem selected : ∀r : Fin 101,
    pick r.val≤6 ∧ baseline (2109+r.val+pick r.val)=true := by decide +kernel

theorem high (k : Nat) :
    395*k+417≤probe k ∧ probe k≤395*k+423 ∧ word (probe k)=true := by
  let r := block k%101
  have h : pick r≤6 ∧ baseline (2109+r+pick r)=true := selected ⟨r,by unfold r;omega⟩
  change block k≤block k+pick r ∧ block k+pick r≤395*k+423 ∧
    word (block k+pick r)=true
  refine ⟨by omega,by unfold block;omega,?_⟩
  have d : 417≤block k := by unfold block;omega
  rw [word,tone,if_neg (by omega),←h.2,baseline,baseline,if_neg (by omega),if_neg (by omega)]
  exact bit.same (by unfold r;omega)

theorem cover (d : Nat) (l : 1≤d) (u : d≤395*m) :
    ∃k,k<m ∧ d+22≤probe k ∧ probe k≤d+422 := by
  let k := (d-1)/395
  have h := high k
  refine ⟨k,?_⟩
  unfold k at *
  omega

theorem gap (g : test m dense x t) (l : t<s) (u : s≤t+395*m)
    (h : Blank (run x s)) : False := by
  obtain ⟨q,a,b,c⟩ := cover (m:=m) (s-t) (by omega) (by omega)
  have k := high q
  have v := (g _ (by unfold length;omega) (Or.inr (Or.inr ⟨_,a,rfl⟩))).trans k.2.2
  rw [show t+probe q=s+(t+probe q-s) by omega,run_add,h _ (by omega) (by omega)] at v
  contradiction

theorem front (g : test m dense x t) (b : Nat → Bool) (s : Nat)
    (h : ∀j,j≤6 → run x (t+j) sensor=b (s+j)) :
    Fixed.signature b s=true := by
  have a (j : Nat) (l : j≤6) : b (s+j)=word j :=
    (h _ l).symm.trans (g _ (by unfold length;omega) (Or.inr (Or.inl l)))
  have u : b s=word 0 := a 0 (by decide)
  rw [Fixed.signature,u,a 1 (by decide),a 2 (by decide),a 3 (by decide),
    a 4 (by decide),a 5 (by decide),a 6 (by decide)]
  decide +kernel

theorem shift (m : Nat) (dense : Bool) (x : Row) (t j : Nat) :
    test m dense x (t+j) ↔ test m dense (run x t) j := by
  unfold test
  simp only [←run_add,Nat.add_assoc]

end Rule30.TagRelay.Apex.Beacon.Long
