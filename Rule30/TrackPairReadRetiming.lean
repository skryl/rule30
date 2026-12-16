import Rule30.TrackPairReadPlain

/-! The two-dimensional scan only depends on its prefix through
tap j+2. Every query may be postponed independently by an arbitrary
multiple of 2^(j+3) strobes. No calibration enters the schedule. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Serial (proposal live value date offset)
set_option Elab.async false
set_option maxHeartbeats 2200000

def good (v : Nat → Bool → Bool) (i : Nat) :=
  v i true=true ∧ v i false=false ∧ ∀j,j<i → ∀a,v j a=false

theorem limited {v : Nat → Bool → Bool} {k i : Nat}
    (d : v k true≠v k false) (l : good v i) : i≤k := by
  by_cases h : k<i
  · exact False.elim (d ((l.2.2 k h true).trans (l.2.2 k h false).symm))
  omega

theorem copy {v w : Nat → Bool → Bool} {k i : Nat}
    (e : ∀j,j≤k → ∀a,v j a=w j a) (d : v k true≠v k false) :
    good v i ↔ good w i := by
  have q : w k true≠w k false := by rw [←e k (Nat.le_refl _) true,←e k (Nat.le_refl _) false];exact d
  constructor
  · intro g
    have h := limited d g
    exact ⟨(e i h true).symm.trans g.1,(e i h false).symm.trans g.2.1,
      fun j l a => (e j (by omega) a).symm.trans (g.2.2 j l a)⟩
  intro g
  have h := limited q g
  exact ⟨(e i h true).trans g.1,(e i h false).trans g.2.1,
    fun j l a => (e j (by omega) a).trans (g.2.2 j l a)⟩

def level (z : Word) := 3*(proposal z).length
def later (z : Word) := 2^(level z+3)
def last (p : CTS.Program) (z : Word) := (panel p).distance (level z+2)-1

theorem here (p : CTS.Program) (z : Word) :
    offset (panel p) (last p z)=(panel p).tap (level z+2) := by
  have b := (panel p).geometry (level z+2)
  unfold offset last
  omega

theorem apart (p : CTS.Program) (w z : Word) :
    value p ((Queue.code p).row w) z (last p z) true≠
    value p ((Queue.code p).row w) z (last p z) false := by
  have d : date p z false=date p z true+2^(level z+2) := by
    simp only [date,level,height,Bool.false_eq_true,if_false,if_true,Nat.pow_add]
    omega
  rw [value,value,Queue.encoded,Queue.install,Queue.Panel.deck,(panel p).clock,
    (panel p).clock,here,d,←Nat.add_assoc]
  exact Ne.symm ((panel p).cell _ _).1

def query (p : CTS.Program) (x : Row) (_z : Word)
    (times : Nat → Bool → Nat) (i : Nat) (a : Bool) :=
  (panel p).after x (times i a) (offset (panel p) i)

def legal (p : CTS.Program) (z : Word) (times : Nat → Bool → Nat) :=
  ∀i a,∃k,times i a=date p z a+later z*k

theorem retime (p : CTS.Program) (w z : Word) (times : Nat → Bool → Nat)
    (h : legal p z times) (i : Nat) :
    good (query p ((Queue.code p).row w) z times) i ↔
      good (value p ((Queue.code p).row w) z) i := by
  symm
  apply copy _ (apart p w z)
  intro j l a
  have g := (panel p).decreasing (show level z+2<level z+3 by omega)
  rw [←here] at g
  have f : (panel p).tap (level z+3)<offset (panel p) j := by unfold offset at *;omega
  obtain ⟨k,b⟩ := h j a
  rw [query,value,Queue.encoded,Queue.install,Queue.Panel.deck,(panel p).clock,
    (panel p).clock,b,←Nat.add_assoc]
  exact ((panel p).periodic _ _ k _ f).symm

end Rule30.TrackPairRead.Short
