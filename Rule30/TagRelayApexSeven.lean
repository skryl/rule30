import Rule30.TagRelayApexSensor

/-! The unclocked detector reads one fixed column from time zero. A match ends at the first changed tick and never occurs again. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

namespace Fixed

def signature (s : Nat → Bool) (t : Nat) :=
  !s t && s (t+1) && s (t+2) && s (t+3) && !s (t+4) && !s (t+5) && s (t+6)

def alarm (x : Row) := signature (fun t => run x t sensor)

private theorem same {s u : Nat → Bool} {t r : Nat}
    (e : ∀j : Nat,j≤6 → s (t+j)=u (r+j)) : signature s t=signature u r := by
  unfold signature
  have a : s t=u r := e 0 (by decide)
  rw [a,e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),e 5 (by decide),e 6 (by decide)]

private theorem absent (t : Nat) : signature baseline t=false := by
  have a : ∀k : Fin 763,signature baseline k.val=false := by decide +kernel
  by_cases h : t<763
  · exact a ⟨t,h⟩
  let r := 662+(t-662)%101
  refine (same (r:=r) ?_).trans (a ⟨r,by unfold r;omega⟩)
  intro j _
  unfold r
  rw [baseline,baseline,if_neg (by omega),if_neg (by omega)]
  exact bit.same (by omega)

theorem unique (i : Nibble) (t : Nat) :
    signature (tone i) t=true ↔ i=5 ∧ t=2109 := by
  by_cases h : i=5 ∧ 2109≤t ∧ t≤2115
  · obtain ⟨rfl,_,_⟩ := h
    have a : ∀k : Fin 7,signature (tone 5) (2109+k.val)=true ↔ 2109+k.val=2109 :=
      by decide +kernel
    have b := a ⟨t-2109,by omega⟩
    dsimp only at b
    rw [show 2109+(t-2109)=t by omega] at b
    simp [b]
  have e : signature (tone i) t=signature baseline t := by
    apply same
    intro j l
    rw [tone,if_neg (by rintro ⟨p,q⟩;exact h ⟨p,by omega,by omega⟩)]
  rw [e,absent]
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨p,q⟩
  exact h ⟨p,by omega,by omega⟩

theorem detects {x : Row} {i : Nibble} (g : Ready x lower i) (t : Nat) :
    alarm x t=true ↔ i=5 ∧ t=2109 := by
  have e : (fun u => run x u sensor)=tone i := funext (trace g)
  rw [alarm,e,unique]

theorem encoded_alarm (label : List Bool → Nibble) (w : List Bool) (t : Nat) :
    alarm ((encoder label).row w) t=true ↔ label w=5 ∧ t=2109 := by
  rw [physical,detects (ready _)]

private def copyAt (k : Nat) : Nat := [557,553,436,498,533,532][k]!

private theorem copies : ∀k : Fin 6,∀r : Fin 6,
    tone 5 (2115-k.val+r.val)=baseline (copyAt k.val+r.val) ∧
    copyAt k.val+r.val<662 := by decide +kernel

/-- Every six-tick word on the marked column occurs on every other
column. Thus no shorter word at this site distinguishes phase 5 by
occurrence alone. -/
theorem minimal {x y : Row} {i : Nibble} (g : Ready x lower 5) (h : Ready y lower i)
    (t : Nat) : ∃u,∀j : Nat,j<6 → run x (t+j) sensor=run y (u+j) sensor := by
  by_cases e : t≤2115 ∧ 2115<t+6
  · refine ⟨copyAt (2115-t),?_⟩
    intro j l
    have a := copies ⟨2115-t,by omega⟩ ⟨j,l⟩
    dsimp only at a
    rw [show 2115-(2115-t)=t by omega] at a
    rw [trace g,trace h,a.1,tone,if_neg (by have := a.2; omega)]
  refine ⟨t,?_⟩
  intro j l
  rw [trace g,trace h,tone,tone,if_neg (by omega),if_neg (by omega)]

end Fixed


end Rule30.TagRelay.Apex
