import Rule30.HiddenTileHollySpanPlate

/-! A positive-duration cyclic tag simulation with a single spatial
detector. Once empty, the first phase-zero turn always fires. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word config)

variable {x : Row} {ds : Word} {k : Nat} {a b c : Bool}

theorem aligned (l : drain ds≤k) (h : (k-drain ds)%6=0) :
    deck (control ds) k=deck post 0 := by
  have e (m n : Nat) : build (control ds) (k+n) m=build post n m := by
    induction m generalizing n with
    | zero => rfl
    | succ m ih =>
      have w : control ds (k+n)=post n := by
        rw [control,if_neg (by omega),post]
        apply congrArg op
        apply Fin.ext
        unfold phase
        dsimp
        omega
      rw [build,build,w,Nat.add_assoc,ih]
  funext j
  rw [deck,deck,←Nat.add_zero k,e]

theorem Loaded.zero (g : Loaded x a b c ds) (z : source a b c ds k=[])
    (h : (k-drain ds)%6=0) : plate.fires (run x (anchor k)) := by
  have l : drain ds≤k := Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u z)
  have r := (unmasked _ _ _ _ _ l).mpr z
  have v : Ready (orbit x k) post 0 4 := by
    rw [Ready,←aligned l h,←r]
    have q := Ready.after g k
    rw [Nat.zero_add] at q
    exact q
  rw [anchor,run_add,template]
  intro j _ u
  exact common v ref j u

theorem Loaded.due (g : Loaded x a b c ds) (z : source a b c ds k=[]) :
    ∃t,anchor k≤t ∧ t≤anchor (k+5) ∧ plate.fires (run x t) := by
  have l : drain ds≤k := Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u z)
  have w (n : Nat) : source a b c ds (k+n)=[] := by
    induction n with
    | zero => exact z
    | succ n ih =>
      rw [show k+(n+1)=k+n+1 by omega,source.step,ih];rfl
  let d := (6-(k-drain ds)%6)%6
  refine ⟨anchor (k+d),?_,?_,g.zero (w d) (by unfold d;omega)⟩ <;>
    unfold anchor period d <;> omega

def Related (q : CTS.Config rule) (x : Row) :=
  ∃z a b c ds k,Loaded z a b c ds ∧ q=config rule (seed a b c ds) k ∧ x=orbit z k

def simulation : Simulation (@CTS.next rule) (@CTS.halted rule) plate where
  Rel := Related
  finish := by
    rintro _ _ ⟨z,a,b,c,ds,k,g,rfl,rfl⟩ h
    obtain ⟨t,l,_,q⟩ := g.due (k:=k) h
    refine ⟨t-period*k,?_⟩
    rw [orbit,←run_add,Nat.add_sub_of_le (show period*k≤t by unfold anchor at l;omega)]
    exact q
  advance := by
    rintro _ _ ⟨z,a,b,c,ds,k,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨z,a,b,c,ds,k+1,g,(Ivy.Fifo.config.succ rule _ k).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l v
    rw [orbit,←run_add] at v
    obtain ⟨u,e,q⟩ := g.stop _ v
    have r : k=u := by unfold anchor period at *;omega
    exact h (r.symm ▸ q : source a b c ds k=[])

theorem Loaded.init (g : Loaded x a b c ds) :
    simulation.Rel (CTS.initial rule (seed a b c ds)) x :=
  ⟨x,a,b,c,ds,0,g,rfl,by rw [orbit,Nat.mul_zero,run]⟩

theorem Loaded.physical (g : Loaded x a b c ds) :
    Halts CTS.next CTS.halted (CTS.initial rule (seed a b c ds)) ↔ plate.eventually x :=
  simulation.correct g.init

theorem stationary (ds : Word) :
    ∃e : Encoding,∀a b c : Bool,
      let x := e.row [a,b,!c]
      Loaded x a b c ds ∧ simulation.Rel (CTS.initial rule (seed a b c ds)) x ∧
      (plate.eventually x ↔ ¬(a=false ∧ b=true ∧ c=true)) := by
  obtain ⟨e,f⟩ := experiment ds
  refine ⟨e,fun a b c => ?_⟩
  obtain ⟨g,_,_⟩ := f a b c
  exact ⟨g,g.init,g.physical.symm.trans (result a b c ds)⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Span
