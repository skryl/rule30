import Rule30.QueueVetoWest

/-! A static one-row word seven cells or more west of the sender.
All possible first contacts force it at the very first perturbation
of that half-line, always on the same phase. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def sensor (b : Int) : Detector := ⟨b-10,[true,false,false,false],by decide⟩

theorem pattern (x : Row) (b : Int) : (sensor b).fires x ↔
    x (b-10)=true ∧ x (b-9)=false ∧ x (b-8)=false ∧ x (b-7)=false := by
  constructor
  · intro k
    refine ⟨?_,?_,?_,?_⟩
    · rw [show b-10=(sensor b).start+↑(0:Nat) by simp [sensor]]
      exact k ⟨0,by simp [sensor]⟩
    · rw [show b-9=(sensor b).start+↑(1:Nat) by unfold sensor;dsimp;omega]
      exact k ⟨1,by simp [sensor]⟩
    · rw [show b-8=(sensor b).start+↑(2:Nat) by unfold sensor;dsimp;omega]
      exact k ⟨2,by simp [sensor]⟩
    rw [show b-7=(sensor b).start+↑(3:Nat) by unfold sensor;dsimp;omega]
    exact k ⟨3,by simp [sensor]⟩
  rintro ⟨u,v,w,y⟩ ⟨i,h⟩
  change i<4 at h
  have g : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases g with rfl|rfl|rfl|rfl <;> simp only [sensor] <;>
    first | simpa using u | simpa [show b-10+1=b-9 by omega] using v |
      simpa [show b-10+2=b-8 by omega] using w | simpa [show b-10+3=b-7 by omega] using y

theorem blank (h : West x b a 7) : ¬(sensor b).fires x := by
  have e : ∀ p : Fin 13, ¬(ground p.val 10=true ∧ ground p.val 9=false ∧
      ground p.val 8=false ∧ ground p.val 7=false) := by decide +kernel
  have k := e ⟨a%13,by omega⟩
  simp only [ground,field,Nat.mod_mod] at k
  rw [pattern]
  intro f
  exact k ⟨(h 10 (by decide)).symm.trans f.1,(h 9 (by decide)).symm.trans f.2.1,
    (h 8 (by decide)).symm.trans f.2.2.1,(h 7 (by decide)).symm.trans f.2.2.2⟩

theorem depart (h : Lower x b a) (f : First x b t) :
    let u := t+lagAt x b a t
    West (run x u) b 12 8 ∧ Onset (fun i => (sensor b).fires (run x i)) u := by
  have q := timing h f
  have z := synchronized h f
  generalize e : t+lagAt x b a t=u at q z ⊢
  have p := q.1.1
  obtain ⟨v,rfl⟩ : ∃ v,u=v+1 := ⟨u-1,by omega⟩
  have g : West (run x (v+1)) b 12 8 := by
    have r := strict (preserved (t:=v) h (fun i l => q.2 i (by omega)))
    intro i l
    rw [run,r i l,ground,ground,field,field,show (a+v+1)%13=12 by omega]
  refine ⟨g,?_,fun i l => blank (preserved h (fun j m => q.2 j (by omega)))⟩
  dsimp only
  rw [pattern]
  exact ⟨g 10 (by decide),g 9 (by decide),g 8 (by decide),q.1.2.2⟩

theorem spatial (h : Lower x b a) :
    (∃ t, hit (run x t) b) ↔ (sensor b).eventually x := by
  constructor
  · rintro ⟨u,r⟩
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases l : ∃ i<u, hit (run x i) b
      · obtain ⟨i,j,g⟩ := l
        exact ih i j g
      exact ⟨_,(depart h ⟨r,fun i j g => l ⟨i,j,g⟩⟩).2.1⟩
  rintro ⟨u,r⟩
  apply Classical.byContradiction
  intro g
  exact blank (preserved h (fun j _ => (quiet h (fun i e => g ⟨i,e⟩) j).1)) r

end Rule30.QueueVeto.Contact
