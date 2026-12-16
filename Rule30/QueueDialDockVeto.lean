import Rule30.QueueDialDockSignal

/-! Physical single-cell vetoes at all three generated taps. The
stationary column keeps its heartbeat even on windows crossing an edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound (Quiet)

def veto (v : Bits) (j : Nat) :=
  (j=35 ∧ v.c=true ∧ v.a≠v.b) ∨
  (j=24 ∧ v=⟨false,true,true⟩) ∨
  (j=18 ∧ v=⟨true,true,false⟩)

def target (v : Bits) (j : Nat) := d v+25+↑j
def switch (v : Bits) (j : Nat) : Row :=
  let x := run (initial v) (timer v)
  fun i => if i=target v j then !x i else x i

def column (v : Bits) (j t : Nat) :=
  if t<timer v then run (initial v) t 0 else run (switch v j) (t-timer v) 0

variable (v : Bits) (j : Nat)

private theorem representation (h : 1≤j) :
    switch v j=lay (d v) 2 (code v ^^^ 2^(24+j)) := by
  funext i
  simp only [switch,arrive,stage]
  by_cases l : i≤d v
  · rw [if_neg (by unfold target;omega),lay,lay,if_pos l,if_pos l]
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=d v+1+↑k := ⟨(i-d v-1).toNat,by omega⟩
  rw [Tower.Sentry.Canal.upper,Tower.Sentry.Canal.upper,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by unfold target at *;omega : 24+j=k),Bool.xor_true]
  rw [decide_eq_false (by unfold target at *;omega : 24+j≠k),Bool.xor_false]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem checkedVeto (q : veto v j) :
    v.result=true ∧ 1≤j ∧ inspect sleeps 362 2 (code v ^^^ 2^(24+j))=true := by
  rcases q with ⟨rfl,c,u⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases v with ⟨a,b,e⟩
    cases a <;> cases b <;> cases e <;> simp at c u <;> decide +kernel
  · decide +kernel
  decide +kernel

theorem lock (q : veto v j) :
    v.result=true ∧ Off (switch v j) (d v) := by
  obtain ⟨a,b,c⟩ := checkedVeto v j q
  exact ⟨a,by rw [representation _ _ b];exact Tower.Sentry.Canal.silent c _⟩

theorem ordinary (q : veto v j) (t : Nat) : column v j t=Tower.Sentry.Canal.clock t := by
  rw [column]
  split
  · rename_i h
    have a : Quiet (initial v) t := fun k l => earlier v k (by omega)
    exact (a.lower (west v)).current
  rename_i h
  have g : ∀i,Lower (run (switch v j) i) 0 (timer v+i) := by
    intro i
    induction i with
    | zero =>
      rw [run,Nat.add_zero,representation _ _ (checkedVeto v j q).2.1]
      have a := Corridor.links
        (lower (d v) 2 (code v ^^^ 2^(24+j))) (count v)
      rw [show d v-41*↑(count v)=0 by unfold d;omega] at a
      exact a.phase (by unfold count;omega)
    | succ i ih =>
      have a := (lock v j q).2 (count v) i
      rw [show d v-41*↑(count v)=0 by unfold d;omega] at a
      exact ih.next a
  have u := (g (t-timer v)).current
  rwa [show timer v+(t-timer v)=t by omega] at u

theorem vetoed (q : veto v j) :
    Crossing.read (initial v) ∧
    ∀t,¬(column v j t=false ∧ column v j (t+1)=false ∧ column v j (t+2)=false) := by
  refine ⟨(reports v).mpr (lock v j q).1,?_⟩
  intro t
  rw [ordinary _ _ q,ordinary _ _ q,ordinary _ _ q]
  have a : ∀i:Fin 13,¬(Tower.Sentry.Canal.clock i.val=false ∧
      Tower.Sentry.Canal.clock (i.val+1)=false ∧ Tower.Sentry.Canal.clock (i.val+2)=false) := by
    decide +kernel
  have b := a ⟨t%13,by omega⟩
  simp only [Tower.Sentry.Canal.clock,Nat.mod_mod,
    show (t%13+1)%13=(t+1)%13 by omega,show (t%13+2)%13=(t+2)%13 by omega] at *
  exact b

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
