import Rule30.ForwardLoomRegisterLoop
import Rule30.ForwardLoomValveDual

/-! The two-bit register and the western gap both update on the
same orbit. A late request can never be mistaken for an early one. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare
open Valve (join ray above aligned At probe)
open Center (words_equal)

def Merged (x : Row) (n d : Nat) :=
  ∃ y, Ready y (n+1) ∧ aligned (n+1) d ∧ x=join y d

variable {x : Row} {n j k d t : Nat}

theorem Merged.live (h : Merged x n d) : Valve.Live x n d := by
  obtain ⟨y,q,a,rfl⟩ := h
  exact ⟨_,q.armed,a,rfl⟩

theorem memory (x : Row) (n : Nat) (b : t≤d) :
    state (run (join x d) t) (n+1)=state (run x t) (n+1) := by
  rw [bits,bits]
  apply words_equal
  intro j _
  exact above _ _ _ _ (by dsimp [ray,site];omega)

theorem sampleAt (x : Row) (n : Nat) (b : t≤d) :
    sample (run (join x d) t) (n+1)=sample (run x t) (n+1) := by
  simp only [sample,←run_add]
  congr 1 <;> apply above <;> dsimp [ray,site] <;> omega

theorem same (x : Row) (n : Nat) (b : 11*j≤d) :
    accepted (join x d) (n+1) j ↔ accepted x (n+1) j := by
  rw [accepted,accepted,request,request,memory _ _ b,sampleAt _ _ b]

theorem earliest (x : Row) (n : Nat) (b : 11*j≤d) :
    First (join x d) (n+1) j ↔ First x (n+1) j := by
  constructor
  · intro h
    exact ⟨(same _ _ b).mp h.1,fun i hi g =>
      h.2 i hi ((same _ _ (by omega)).mpr g)⟩
  intro h
  exact ⟨(same _ _ b).mpr h.1,fun i hi g =>
    h.2 i hi ((same _ _ (by omega)).mp g)⟩

theorem Merged.next (h : Merged x n d) (b : 11≤d) (g : ¬request x (n+1)) :
    Merged (run x 11) n (d-11) ∧
    state (run x 11) (n+1)=update (state x (n+1)) (sample x (n+1)) ∧
    ∀ i<11, ¬probe.fires (run x i) := by
  have r := h.live
  obtain ⟨y,q,a,rfl⟩ := h
  have z := (changed q).2 (fun f => g ((same y n (j:=0) (d:=d) (by omega)).mpr f))
  have v : ¬Rotor.Front.Pair.Compass.Queue.Flare.low y (site (n+1)) 0 :=
    fun f => q.armed.aperture.mpr f z.1.armed.2
  have p := Valve.miss q.armed (by omega) a b v
  refine ⟨⟨_,z.1,p.2.1,p.2.2.1⟩,?_,(r.miss b
    (fun f => v ((Valve.sampled _ _ b).mp f))).2⟩
  change state _ _=update (state (run (join y d) 0) _) (sample (run (join y d) 0) _)
  rw [memory _ _ b,memory _ _ (by omega),sampleAt _ _ (by omega)]
  exact z.2

theorem Merged.time (h : Merged x n d) (t : Nat) :
    At x t ↔ ∃ k, First x (n+1) k ∧ t=11*k+22+flightTime n ∧ t<d := by
  obtain ⟨y,q,a,rfl⟩ := h
  rw [Valve.exact_time (Valve.raise q.armed) a,Valve.advance q.armed,Register.exact q]
  constructor
  · rintro ⟨⟨k,r,z⟩,b⟩
    dsimp [flightTime] at *
    exact ⟨k,(earliest _ _ (by omega)).mpr r,by omega,b⟩
  rintro ⟨k,r,z,b⟩
  dsimp [flightTime] at *
  exact ⟨⟨k,(earliest _ _ (by omega)).mp r,by omega⟩,b⟩

theorem Merged.heard (h : Merged x n d) :
    probe.eventually x ↔ ∃ k, accepted x (n+1) k ∧ 11*k+22+flightTime n<d := by
  constructor
  · rintro ⟨t,f⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases b : ∃ i<t, probe.fires (run x i)
      · obtain ⟨i,a,g⟩ := b
        exact ih i a g
      obtain ⟨k,z,e,u⟩ := (h.time _).mp ⟨f,fun i hi r => b ⟨i,hi,r⟩⟩
      exact ⟨k,z.1,by omega⟩
  rintro ⟨k,r,u⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ i<k, accepted x (n+1) i
    · obtain ⟨i,a,g⟩ := b
      exact ih i a g (by omega)
    exact ⟨_,((h.time _).mpr ⟨k,⟨r,fun i hi z => b ⟨i,hi,z⟩⟩,rfl,u⟩).1⟩

end Rule30.ForwardLoom.Register
