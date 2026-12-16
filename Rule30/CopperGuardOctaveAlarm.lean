import Rule30.CopperGuardOctaveBridge

/-! A fixed one-column detector after the travelling pulse.
The tenth tick either closes the first adjacent zeros or starts
an infinite sequence of ten-tick NAND passes. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false
open Quick (Agree Ready)
open Quick.Seven
open Quick.Seven.Jump (front time)
open Quick.Decade (packed rewind)
namespace Flight


def Answer (x : Row) (d : Nat) (b : Bool) : Prop :=
  (b=true → FirstPair x 0 d) ∧ (b=false → Quiet x ∧
    ∃y,Ready y ∧ run x d=Quick.Decade.row y)

def Clean (x : Row) (d : Nat) := ∀i≤d,¬Pair x 0 i

variable {x : Row} {b p : Bool} {d t z : Nat}

theorem Clean.restore (a : Clean x d) (v : Pair x 0 t) :
    d<t ∧ Pair (run x d) 0 (t-d) := by
  have l : d<t := Nat.lt_of_not_ge (fun u => a _ u v)
  refine ⟨l,by omega,?_⟩
  rw [←run_add,←run_add,show d+(t-d-1)=t-1 by omega,show d+(t-d)=t by omega]
  exact v.2

theorem Answer.later (h : Answer (run x d) t b) (a : Clean x d) :
    Answer x (d+t) b := by
  constructor
  · intro u
    have f := h.1 u
    refine ⟨shift f.1,?_⟩
    intro i l e
    obtain ⟨w,r⟩ := a.restore e
    exact f.2 _ (by omega) r
  intro u
  obtain ⟨q,y,k,e⟩ := h.2 u
  rw [run_add]
  exact ⟨fun _ r => q _ (a.restore r).2,y,k,e⟩

theorem Answer.first (h : Answer x d b) : FirstPair x 0 t ↔ b=true ∧ t=d := by
  constructor
  · intro r
    have m : b=true := by
      cases v : b
      · exact False.elim ((h.2 v).1 _ r.1)
      rfl
    exact ⟨m,unique r (h.1 m)⟩
  rintro ⟨m,rfl⟩
  exact h.1 m

theorem Answer.report (h : Answer x d b) : (∃t,Pair x 0 t) ↔ b=true := by
  refine ⟨?_,fun r => ⟨_,(h.1 r).1⟩⟩
  rintro ⟨t,v⟩
  cases u : b
  · exact False.elim ((h.2 u).1 _ v)
  rfl

theorem Answer.silent (h : Answer x d b) : Quiet x ↔ b=false :=
  ⟨fun r => Bool.eq_false_iff.mpr (fun v => r _ (h.1 v).1),fun u => (h.2 u).1⟩

theorem ten (r : Ready z) : Quiet (Quick.Decade.row z) := by
  rintro i ⟨l,a,e⟩
  rw [Quick.Decade.timing r,decide_eq_false_iff_not] at a e
  omega

theorem tap (h : z.testBit 0=b)
    (r : b=false → Ready (Watched.tick false z)) :
    Answer (packed (Quick.Decade.ground 9) z) 1 b := by
  constructor
  · intro u
    refine ⟨⟨by decide,rfl,?_⟩,fun _ l e => by have := e.1;omega⟩
    change localRule true false (z.testBit 0)=false
    rw [h,u];rfl
  intro u
  have a : run (packed (Quick.Decade.ground 9) z) 1=Quick.Decade.row (Watched.tick false z) := by
    change step (packed (Quick.Decade.ground 9) z)=_
    rw [←Quick.Decade.restore 9,Quick.Decade.one]
    · rfl
    change z.testBit 0=false
    exact h.trans u
  refine ⟨?_,_,r u,a⟩
  intro i v
  have c : Clean (packed (Quick.Decade.ground 9) z) 1 := by
    rintro j l ⟨w,_,e⟩
    rw [show j=1 by omega,a,show Quick.Decade.row _ 0=true by rfl] at e
    contradiction
  have e := (c.restore v).2
  rw [a] at e
  exact ten (r u) _ e

theorem alarm (h : Agree z (front p) 25) (s v : Bool) :
    Answer (packed (socket s) (toggle v z)) 10 (Jump.read s p ^^ v) := by
  obtain ⟨a,b⟩ := pins h s v
  obtain ⟨_,k,r⟩ := bridge h s v
  have g : Clean (packed (socket s) (toggle v z)) 9 := by
    rintro i l ⟨w,e,f⟩
    have y := (schedule s).2.2 ⟨i-1,by omega⟩
    dsimp only at y
    rw [show i-1+1=i by omega,←a _ (by omega),←a _ (by omega),e,f] at y
    contradiction
  apply Answer.later (d:=9) (t:=1) _ g
  rw [b]
  apply tap k
  intro u
  have m := r u
  rw [sample,show 10=9+1 by decide,Quick.Decade.word,(schedule s).2.1] at m
  exact m


end Flight

end Rule30.Copper.GuardOctave
