import Rule30.PentaTollSwiftBootSoloSyncDate

/-! A single fixed spatial pattern for each desired pair of phase
and pickup values. The pattern itself forces all forty future
clock samples, even on rows that have arbitrary eastern extensions.
Consequently no off-phase match is possible on an installed orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

def request (p : Phase) (q b : Bool) :=
  Attach.board p.tape q (fun _=>b)

private def window (n : Nat) (v : Row) : Detector where
  start := -34306
  pattern := List.ofFn (fun j : Fin (n+1)=>v (-34306+↑j.val))
  nonempty := fun h=>Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp h)

private theorem window_fires (n : Nat) (x v : Row) :
    (window n v).fires x ↔ ∀i : Int,-34306≤i → i≤ -34306+↑n → x i=v i := by
  simp only [Detector.fires,window,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l r
    have a := h ⟨(i+34306).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at a
    rwa [show (-34306:Int)+↑(i+34306).toNat=i by omega] at a
  intro h j
  have t : j.val<n+1 := Nat.lt_of_lt_of_eq j.isLt List.length_ofFn
  exact h (-34306+↑j.val) (by omega) (by omega)

def plate (p : Phase) (q b : Bool) := window 34526 (request p q b)

variable {x : Row} {p : Phase} {q b : Bool}

theorem match_iff :
    (plate p q b).fires x ↔ ∀i : Int,-34306≤i → i≤220 → x i=request p q b i :=
  window_fires 34526 x _

set_option exponentiation.threshold 512 in
theorem register (p : Phase) (a : Bool) (u : East) :
    Attach.board p.tape a u 208=(!a) := by
  rw [Attach.board,if_neg (by decide),if_pos (by decide)]
  cases a <;> decide +kernel

theorem read (p : Phase) (q b a : Bool) (u : East) :
    (plate p q b).fires (Attach.board p.tape a u) ↔ a=q ∧ u 0=b := by
  rw [match_iff]
  constructor
  · intro h
    have e := h 208 (by decide) (by decide)
    rw [request,register,register] at e
    exact ⟨Bool.not_inj e,h 220 (by decide) (by decide)⟩
  rintro ⟨rfl,rfl⟩ i _ r
  by_cases e : i=220
  · subst i;rfl
  simp only [request,Attach.board,if_pos (show i<220 by omega)]

theorem forced (h : (plate p q b).fires x) : clock x := by
  let y := Attach.board p.tape q (Attach.east x)
  have e (i : Int) (l : -34306≤i) : x i=y i := by
    by_cases a : i<220
    · rw [match_iff] at h
      rw [h i l (by omega)]
      simp only [y,request,Attach.board,if_pos a]
    rw [show y=Attach.board _ _ _ from rfl,Attach.board,if_neg (by omega),if_neg a,Attach.east,
      show (220:Int)+↑(i-220).toNat=i by omega]
  have same (n : Nat) (u : n≤28372) :
      run (run x 344) n (-5590)=run (run y 344) n (-5590) := by
    rw [←run_add,←run_add]
    exact cone e _ _ (by omega)
  have g : Signal (run y 344) 0 := (timed p q (Attach.east x)).marked 0
  refine ⟨(same _ (by omega)).trans g.1,fun j=>(same _ (by omega)).trans (g.2.1 j),?_⟩
  intro j
  have := (highs j).1
  exact (same _ (by unfold probe;omega)).trans (g.2.2 j)

theorem fires (p : Phase) (q b a : Bool) (w : List Bool) (t : Nat) :
    let x := p.raw a w
    (plate p q b).fires (run x t) ↔ ∃k,t=69537*k ∧ p.phase x k=q ∧ seen x k=b := by
  let x := p.raw a w
  have e (k : Nat) : (plate p q b).fires (run x (69537*k)) ↔ p.phase x k=q ∧ seen x k=b := by
    have f := p.orbit a w k
    dsimp only at f
    rw [show x=p.raw a w from rfl,f,read]
    rfl
  constructor
  · intro h
    have s := forced h
    rw [p.installed,dates] at s
    obtain ⟨k,rfl⟩ := s
    exact ⟨k,rfl,(e k).mp h⟩
  rintro ⟨k,rfl,u⟩
  exact (e k).mpr u

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
