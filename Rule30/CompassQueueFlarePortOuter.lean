import Rule30.CompassQueueFlarePortRun

/-! A second, earlier entrance. On each wait, at tick nine, a pair
of adjacent lows requests the next launch. Either single low is
rejected. Higher cells are still unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center (word_bit)
open Center.Reverse (word short)

def Rest (x : Row) (a : Int) := Base x a 47 ∧ word x a 9=120

def doubleLow (x : Row) (a : Int) (j : Nat) :=
  run x (11*j+9) (a+9)=false ∧ run x (11*j+9) (a+10)=false

def firstDouble (x : Row) (a : Int) (j : Nat) :=
  doubleLow x a j ∧ ∀ i<j, ¬doubleLow x a i

variable {x : Row} {a : Int} {n j : Nat}

theorem Rest.ready (h : Rest x a) : Ready x a :=
  ⟨h.1,by rw [←shrink x a 9 8 (by decide),h.2]⟩

theorem Rest.zero (h : Rest x a) : ¬request x a 0 := by
  intro e
  have u : x (a+8)=true := e.2
  rw [←show (word x a 9).testBit 8=x (a+8) from word_bit _ _ (by decide),h.2] at u
  contradiction

theorem Waiting.mid (h : Waiting x a) (t : Nat) (e : t≤11) :
    Band (run x t) (a+5) (52+39*↑t) 11 (hold t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := (ih (by omega)).next (fixed (by decide) (wait ⟨t,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (52:Int)+39*↑t+39=52+39*↑(t+1:Nat) by omega] at v
    exact v

private def two (p q r s t : Bool) :=
  localRule (localRule p q r) (localRule q r s) (localRule r s t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem states : ∀ i : Fin 2048,(hold 9).testBit i.val=true →
    let u := i.val.testBit
    ((two (u 0) (u 1) (u 2) (u 3) (u 4)=false ∧
      two (u 1) (u 2) (u 3) (u 4) (u 5)=true) ↔
       (u 4=false ∧ u 5=false)) := by decide +kernel

private theorem test (h : (hold 9).testBit (word x (a+5) 11)=true) :
    (run x 2 (a+7)=false ∧ run x 2 (a+8)=true) ↔
      x (a+9)=false ∧ x (a+10)=false := by
  have v := states ⟨word x (a+5) 11,short ..⟩ h
  dsimp only at v
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at v
  simp only [run,Rule30.step]
  unfold two at v
  rw [show a+7-1-1=a+5+↑(0:Nat) by omega,show a+7-1=a+5+↑(1:Nat) by omega,
    show a+5+↑(1:Nat)+1=a+5+↑(2:Nat) by omega,show a+7+1-1=a+5+↑(2:Nat) by omega,
    show a+7+1+1=a+5+↑(4:Nat) by omega,show a+7+1=a+5+↑(3:Nat) by omega,
    show a+7=a+5+↑(2:Nat) by omega,show a+8-1-1=a+5+↑(1:Nat) by omega,
    show a+8-1+1=a+5+↑(3:Nat) by omega,show a+8-1=a+5+↑(2:Nat) by omega,
    show a+8+1-1=a+5+↑(3:Nat) by omega,show a+8+1+1=a+5+↑(5:Nat) by omega,
    show a+8+1=a+5+↑(4:Nat) by omega,show a+8=a+5+↑(3:Nat) by omega,
    show a+9=a+5+↑(4:Nat) by omega,show a+10=a+5+↑(5:Nat) by omega]
  exact v

theorem Waiting.predict (h : Waiting x a) :
    (run x 11 (a+7)=false ∧ run x 11 (a+8)=true) ↔
      run x 9 (a+9)=false ∧ run x 9 (a+10)=false := by
  rw [show 11=9+2 by decide,run_add]
  exact test (h.mid 9 (by decide)).2

theorem propagate (h : Ready x a) (e : ∀ i≤j, ¬request x a i) :
    request x a (j+1) ↔ doubleLow x a j := by
  have z := before (j:=j) h (fun i hi => e i (by omega))
  rcases z with z|z
  · rw [request,doubleLow,Nat.mul_succ,run_add,run_add]
    exact z.predict
  exact False.elim (e _ (by omega) z.pair)

theorem Rest.quiet (h : Rest x a) :
    (∀ i≤j,¬request x a i) ↔ ∀ i<j,¬doubleLow x a i := by
  induction j with
  | zero =>
    refine ⟨fun _ i hi => False.elim (by omega),fun _ i hi => ?_⟩
    rw [show i=0 by omega]
    exact h.zero
  | succ j ih =>
    constructor
    · intro e i hi v
      exact e (i+1) (by omega) ((propagate h.ready (fun k hk => e k (by omega))).mpr v)
    intro e i hi
    have u := ih.mpr (fun k hk => e k (by omega))
    by_cases z : i≤j
    · exact u i z
    rw [show i=j+1 by omega,propagate h.ready u]
    exact e j (by omega)

theorem Rest.first (h : Rest x a) (j : Nat) :
    firstRequest x a (j+1) ↔ firstDouble x a j := by
  constructor
  · intro e
    have u : ∀ i≤j, ¬request x a i := fun i hi => e.2 i (by omega)
    exact ⟨(propagate h.ready u).mp e.1,h.quiet.mp u⟩
  intro e
  have u := h.quiet.mpr e.2
  exact ⟨(propagate h.ready u).mpr e.1,fun i hi => u i (by omega)⟩

theorem Rest.time (h : Rest x (site n)) (t : Nat) :
    Flare.first x t ↔ ∃ j,firstDouble x (site n) j ∧ t=11*j+40+26*n := by
  rw [Port.time h.ready]
  constructor
  · rintro ⟨j,b,e⟩
    cases j with
    | zero => exact False.elim (h.zero b.1)
    | succ j => exact ⟨j,(h.first _).mp b,by unfold flightTime at e;omega⟩
  rintro ⟨j,b,e⟩
  exact ⟨j+1,(h.first _).mpr b,by unfold flightTime;omega⟩

theorem Rest.exact (h : Rest x (site n)) :
    rings x ↔ ∃ j,doubleLow x (site n) j := by
  rw [Port.exact h.ready]
  constructor
  · rintro ⟨j,b⟩
    apply Classical.byContradiction
    intro e
    exact (h.quiet (j:=j)).mpr (fun k _ v => e ⟨k,v⟩) j (by omega) b
  rintro ⟨j,b⟩
  apply Classical.byContradiction
  intro e
  exact (h.quiet (j:=j+1)).mp (fun k _ v => e ⟨k,v⟩) j (by omega) b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
