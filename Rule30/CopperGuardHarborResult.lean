import Rule30.CopperGuardHarborFork

/-! One passive detector in autonomous and diagnostic runs.
Both sites D and B of the fifth generated state are decisive.
Inverting both restores the report at a different date. -/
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
namespace Trial

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Ruler (frame)

variable {v : State} {i : Int} {d b c : Bool}


theorem autonomous (d : Bool) :
    ((∃t,Pair (start d) 1 t) ↔ d=false) ∧
    (Quiet (start d) ↔ d=true) ∧
    (∀t,FirstPair (start d) 1 t ↔ d=false ∧ t=15976) := by
  cases d
  · exact ⟨⟨fun _ => rfl,fun _ => ⟨_,longRun.hit.1⟩⟩,
      ⟨fun q => False.elim (q _ longRun.hit.1),fun e => by contradiction⟩,
      fun t => (longRun.exact.2 t).trans (and_congr (iff_of_true rfl rfl) Iff.rfl)⟩
  exact ⟨⟨fun ⟨_,q⟩ => False.elim (shortRun.silent _ q),fun e => by contradiction⟩,
    ⟨fun _ => rfl,fun _ => shortRun.silent⟩,
    fun _ => ⟨fun q => False.elim (shortRun.silent _ q.1),fun q => by cases q.1⟩⟩

theorem independent (d : Bool) (k : Nat) :
    Mounted (run (start d) (512*k)) (39+↑(512*k:Nat)) (orbit key (init d) k) :=
  (loaded d).forever k

theorem restored (d b a c : Bool) (k : Nat) :
    Mounted (run (branch d b a c) (512*k)) (2599+↑(512*k:Nat))
      (orbit key ⟨d,b,a,c⟩ k) :=
  (switch d b a c).forever k

def history (d b : Bool) (t : Nat) :=
  if t<2560 then run (start false) t 1
  else run (branch d b false false) (t-2560) 1

def mark (f : Nat → Bool) (t : Nat) := 0<t ∧ f (t-1)=false ∧ f t=false
def earliest (f : Nat → Bool) (t : Nat) := mark f t ∧ ∀i<t,¬mark f i

theorem prior (d b : Bool) (l : t≤2560) :
    history d b t=run (start false) t 1 := by
  by_cases e : t<2560
  · exact if_pos e
  rw [history,if_neg e,show t=2560 by omega,Nat.sub_self,run,replacement,
    if_neg (by decide),if_neg (by decide),if_neg (by decide),if_neg (by decide)]

theorem clean (d b : Bool) (l : t≤2560) : ¬mark (history d b) t := by
  rintro ⟨u,p,q⟩
  rw [prior d b (by omega)] at p
  rw [prior d b l] at q
  exact longRun.hit.2 t (by omega) ⟨u,p,q⟩

theorem after (d b : Bool) (t : Nat) :
    mark (history d b) (2560+t) ↔ Pair (branch d b false false) 1 t := by
  by_cases v : t=0
  · subst t
    exact iff_of_false (clean _ _ (by decide)) (fun g => by have := g.1;omega)
  rw [mark,history,history,if_neg (by omega),if_neg (by omega),
    show 2560+t-1-2560=t-1 by omega,show 2560+t-2560=t by omega,Pair]
  exact and_congr (by omega) Iff.rfl

theorem first (d b : Bool) (t : Nat) :
    earliest (history d b) t ↔ (d ^^ b)=true ∧ t=2560+10*rounds d b+6 := by
  constructor
  · intro h
    have l : 2560<t := Nat.lt_of_not_ge (fun q => clean d b q h.1)
    have u : FirstPair (branch d b false false) 1 (t-2560) := by
      refine ⟨(after d b _).mp ?_,?_⟩
      · rw [show 2560+(t-2560)=t by omega];exact h.1
      intro i y r
      exact h.2 (2560+i) (by omega) ((after d b _).mpr r)
    have q := ((routes d b).exact.2 _).mp u
    exact ⟨q.1,by have := q.2;omega⟩
  rintro ⟨u,e⟩
  have h := ((routes d b).exact.2 _).mpr ⟨u,rfl⟩
  rw [e,Nat.add_assoc]
  refine ⟨(after d b _).mpr h.1,?_⟩
  intro i l q
  by_cases w : i≤2560
  · exact clean d b w q
  apply h.2 (i-2560) (by omega)
  apply (after d b _).mp
  rwa [show 2560+(i-2560)=i by omega]

theorem xor (d b : Bool) :
    (∃t,mark (history d b) t) ↔ (d ^^ b)=true := by
  constructor
  · rintro ⟨i,l⟩
    have w : 2560<i := Nat.lt_of_not_ge fun e => clean d b e l
    cases u : d ^^ b
    · have q := ((routes d b).exact.1).mpr u
      apply False.elim
      apply q (i-2560)
      apply (after d b _).mp
      rwa [show 2560+(i-2560)=i by omega]
    rfl
  intro u
  exact ⟨_,((first d b _).mpr ⟨u,rfl⟩).1⟩


end Trial

end Rule30.Copper.GuardHarbor
