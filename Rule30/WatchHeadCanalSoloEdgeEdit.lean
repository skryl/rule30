import Rule30.WatchHeadCanalSoloEdgeAlarm

/-! A one-cell intervention at the new eastern edge overrides
the input in either direction, regardless of any data farther east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

def edit (x : Row) (j : Int) (p : Bool) : Row := fun i =>
  if i=j+152 then p else x i

variable {x : Row} {j : Int} {b : Bool}

theorem replace (h : Prefix x j 153 (gate b)) (p : Bool) :
    Prefix (edit x j p) j 153 (gate p) := by
  refine ⟨?_,?_⟩
  · intro i hi;rw [edit,if_neg (by omega),h.west i hi]
  intro i hi
  by_cases g : i=152
  · subst i;rw [edit,if_pos (by omega),(edgeBit p).2]
  rw [edit,if_neg (by omega),←h.packet i hi]
  exact (show ∀p b,∀u : Fin 152,(gate p).testBit u.val=(gate b).testBit u.val
    by decide +kernel) p b ⟨i,by omega⟩

def splice (x : Row) (j : Int) (p : Bool) (t : Nat) :=
  if t<396 then run x t else run (edit (run x 396) (j+36) p) (t-396)

theorem intervene (h : Prefix x j 343 (source b)) (l : 137≤j) (p : Bool) :
    (∃t,splice x j p (t+137) 0≠splice x j p t 0) ↔ p=true := by
  have e := replace (route h).1 p
  constructor
  · intro g
    cases p
    · have f (t : Nat) : splice x j false t 0=beatAt j t 0 := by
        rw [splice]
        split
        · exact before h l (by omega)
        rw [silent e (by omega)]
        unfold beatAt Steer.wall Steer.base;congr 2;omega
      obtain ⟨t,z⟩ := g
      exfalso;apply z
      rw [f,f];unfold beatAt Steer.wall Steer.base;congr 2;omega
    rfl
  intro hp
  obtain ⟨u,g⟩ := (actual e (by omega)).2 hp
  refine ⟨396+u,?_⟩
  rw [splice,splice,if_neg (by omega),if_neg (by omega),
    show 396+u+137-396=u+137 by omega,show 396+u-396=u by omega]
  exact g

theorem junction (h : Prefix x j 343 (source b)) (l : 137≤j) :
    Rounds x j 18 ∧ Returns (run x 396) (j+36) 2 ∧
    run x 396 (j+188)=(!b) ∧ (Alarm x ↔ run x 396 (j+188)=true) := by
  have a := (generated h).2
  refine ⟨waiting h,more (route h).1,a,?_⟩
  rw [station h l,a];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
