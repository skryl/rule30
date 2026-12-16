import Rule30.CopperGuardHarborPortSingleData

/-! A single always-enabled word. Site 44 prints 0101000 at
the first failed gate, ending eight or twenty ticks into it. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}

namespace Single

variable {b : Bool}


def window (f : Nat → Bool) (t : Nat) :=
  !f (t-6) && f (t-5) && !f (t-4) && f (t-3) && !f (t-2) && !f (t-1) && !f t

def test (x : Row) (t : Nat) := 6≤t ∧ window (fun j => run x j 44) t=true
def first (x : Row) (t : Nat) := test x t ∧ ∀i<t,¬test x i
def Quiet (x : Row) := ∀t,¬test x t
def date (x : Row) (k : Nat) := 20*k+finish (long (data (trial x k)))

private theorem offsets :
    (∀b : Bool,∀i : Fin 8,tone b i.val=normal i.val) ∧
    (∀b : Bool,∀i : Fin 21,8≤i.val → i.val≤finish b →
      window (tone b) i.val=decide (i.val=finish b)) := by decide +kernel

private theorem period (i : Nat) : window normal (i+6)=false := by
  have m : ∀j : Fin 20,window normal (j.val+6)=false := by decide +kernel
  have u := m ⟨i%20,by omega⟩
  dsimp only [window,normal] at u ⊢
  rw [show (i%20+6-6)%20=(i+6-6)%20 by omega,
    show (i%20+6-5)%20=(i+6-5)%20 by omega,
    show (i%20+6-4)%20=(i+6-4)%20 by omega,
    show (i%20+6-3)%20=(i+6-3)%20 by omega,
    show (i%20+6-2)%20=(i+6-2)%20 by omega,
    show (i%20+6-1)%20=(i+6-1)%20 by omega,
    show (i%20+6)%20=(i+6)%20 by omega] at u
  exact u

theorem absent (h : ∀i≤t,run x i 44=normal i) : ¬test x t := by
  rintro ⟨l,u⟩
  have y := period (t-6)
  rw [show t-6+6=t by omega] at y
  dsimp only [window] at u y
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),
    h _ (by omega),h _ (by omega)] at u
  exact Bool.noConfusion (u.symm.trans y)

theorem failTrace (f : Fault x k) (h : Ready x) (l : Legal x) (e : t≤date x k) :
    test x t ↔ t=date x k := by
  have g := forced (f.1.restored h) (f.next h l)
  let b := long (data (trial x k))
  have v := limit b
  change t≤20*k+finish b at e
  change _ ↔ t=20*k+finish b
  have y (i : Nat) (a : i≤finish b) : run x (20*k+i) 44=tone b i := by
    rw [run_add]
    exact g i a
  by_cases m : t<20*k+8
  · apply iff_of_false _ (by omega)
    apply absent
    intro j s
    by_cases u : j<20*k
    · exact along f.1 h u
    rw [show j=20*k+(j-20*k) by omega,y _ (by omega),offsets.1 b ⟨j-20*k,by omega⟩]
    unfold normal
    dsimp only
    rw [show (20*k+(j-20*k))%20=(j-20*k)%20 by omega]
  obtain ⟨j,rfl⟩ : ∃j,t=20*k+j := ⟨t-20*k,by omega⟩
  rw [test,and_iff_right (by omega : 6≤20*k+j)]
  dsimp only [window]
  have a (i : Nat) (u : i≤6) : run x (20*k+j-i) 44=tone b (j-i) := by
    rw [show 20*k+j-i=20*k+(j-i) by omega,y _ (by omega)]
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),
    a _ (by decide),a _ (by decide),y _ (by omega)]
  change window (tone b) j=true ↔ _
  have r := offsets.2 b ⟨j,by omega⟩ (show 8≤j by omega) (show j≤finish b by omega)
  dsimp only at r
  rw [r,decide_eq_true_eq]
  omega

theorem earliest (f : Fault x k) (h : Ready x) (l : Legal x) :
    first x (date x k) :=
  ⟨(failTrace f h l (Nat.le_refl _)).mpr rfl,
    fun _ u r => (Nat.ne_of_lt u) ((failTrace f h l (by omega)).mp r)⟩


end Single

end Port

end Rule30.Copper.GuardHarbor
