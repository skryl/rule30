import Rule30.ForwardLoomCycleLiveGate

namespace Rule30.ForwardLoom.Cycle.Live
open Seam

variable {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem station :
    ∃x,low (home (q ^^ odd u.length)) x ∧
      ∀v,Route (Live.input (u++v)) (27*u.length) (Live.scan (odd u.length) v x) := by
  induction h with
  | empty => exact ⟨_,startValue,fun _ => Route.refl _⟩
  | @snoc u q n c h e ih =>
    obtain ⟨x,g,t⟩ := ih
    let o := odd u.length
    let y := Watched.Control.Store.feed (Cycle.frame o c) x
    rw [List.length_append,List.length_singleton,stepOdd,Nat.mul_succ]
    refine ⟨y,(stepFrame o e g).2,fun v => ?_⟩
    rw [List.append_assoc,List.singleton_append]
    apply (t _).join
    rw [expose]
    exact Walk.motion (stepFrame o e) (rhythmFrame _ _) (Cycle.size _ _) g _

theorem view (v : Word) :
    let X := run (Live.input (u++v)) (Cycle.position u)
    Tour X (odd n) ∧ Offer (run X 22) q (arg v) := by
  obtain ⟨x,g,t⟩ := Live.station h
  dsimp only
  rw [Cycle.position,show 54*u.length=2*(27*u.length) by omega,(t v).eq,←status h]
  cases v with
  | cons c w =>
    rw [expose]
    have r := outputFrame g c (Live.rail (!(odd u.length)) w)
    exact ⟨r.1,r.2.2⟩
  | nil =>
    let o := odd u.length
    have e : Walk (home (q ^^ o)) (returnPath o) (latched q) := by
      intro y l
      have a := arrive o q true l
      rw [Bool.and_true] at a
      exact a
    change Tour (Recall.line (returnPath o++Cycle.tail false true) supply x) _ ∧ _
    change _ ∧ Offer (run (Recall.line (returnPath o++Cycle.tail false true) supply x) 22) q true
    rw [combine]
    refine ⟨tour g o _,?_⟩
    have r := Walk.motion e (rhythmReturn _) (n:=9) rfl g
      (Recall.pre (Cycle.tail false true) supply)
    rw [show 22=2*9+4 from rfl,run_add,r.eq]
    exact offer (o:=false) (c:=true) (e g).2 supply


theorem emission (v : Word) :
    let w := u++v
    let X := run (Live.input w) (Cycle.date u.length)
    output X=issued (after (start w) (whereAt w u.length)) := by
  have a := (view h v).2
  have d : Cycle.date u.length=Cycle.position u+22 := rfl
  dsimp only
  rw [d,run_add,a.2.1,←h.position v,Seam.combine,(h.path v).same]
  cases v with
  | nil => exact (issue q (pile n)).symm
  | cons c v =>
    cases c
    · cases q <;> rfl
    exact (issue q (Seam.pad++train v++pile n)).symm

omit h

def enters (w : Word) := 54*(w.length+1)

theorem through {w : Word} (g : first false w=none) :
    ∃y,low (home false) y ∧ Route (Live.input w) (27*(w.length+1)) (state y) := by
  obtain ⟨x,a,t⟩ := Live.station (admit g)
  obtain ⟨y,m,e⟩ := sentinelQuiet _ a
  rw [Nat.mul_succ]
  have j := t []
  rw [List.append_nil] at j
  exact ⟨_,m,j.join e⟩

theorem late {w : Word} (g : first false w=none) (k : Nat) :
    ∃y,low (home false) y ∧
      run (Live.input w) (enters w+18*k)=state y := by
  obtain ⟨x,a,t⟩ := through g
  obtain ⟨y,m,e⟩ := circulates a k
  rw [enters,show 54*(w.length+1)+18*k=2*(27*(w.length+1)+9*k) by omega]
  exact ⟨y,m,(t.join e).eq⟩

end Rule30.ForwardLoom.Cycle.Live
