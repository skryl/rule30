import Rule30.TrackPairReadSnapshot

/-! One row, no history. The function query uses just the absolute
tick, a maximum allowed width and the fixed interpreter constants. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass hiding ray
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (ticket ticketLe plan valid wins date epoch edge period spacious
  ray depth duration within request offer phase)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 1900000

def query (p : CTS.Program) (cap t : Nat) : Option (Int × Nat) :=
  let e := epoch p t
  let b := base p e
  let h := offer p e
  if h.isSome ∧ t=P p*phase e h ∧ depth b≤cap then some (↑t+ray b,depth b)
  else none

def read (x : Row) (q : Option (Int × Nat)) : Bool :=
  match q with
  | some (l,n) => (word x l n).all (fun v => !v)
  | none => false

def hit (p : CTS.Program) (x : Row) (cap t : Nat) :=
  read (run x t) (query p cap t)

variable {p : CTS.Program} {w : Word} {e t cap n : Nat} {l : Int}

theorem whenAsked (p : CTS.Program) (cap t : Nat) :
    let e := epoch p t
    let b := base p e
    query p cap t=if valid p e ∧ t=date p e ∧ depth b≤cap then some (↑t+ray b,depth b)
      else none := by
  have h : (request p (epoch p t)).isSome=true ↔ valid p (epoch p t) := by
    unfold request
    split <;> simp_all
  simp only [query,TrackFlag.Walk.offerCorrect,h,date]

theorem asked (g : query p cap t=some (l,n)) :
    0<n ∧ n≤cap ∧ 2*n≤t.log2 ∧ l=↑t-2-↑n := by
  rw [whenAsked] at g
  split at g
  · rename_i h
    obtain ⟨a,r,b⟩ := h
    obtain ⟨y,z⟩ := Prod.mk.inj (Option.some.inj g)
    have v := period p (epoch p t)
    have q : 2^(16*(epoch p t+1))≤t :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (TrackFlag.Glide.pos p)) (by
        change edge p (epoch p t)≤t;omega)
    have u := Short.ascending q
    rw [Nat.log2_two_pow] at u
    have d : base p (epoch p t)≤epoch p t := ticketLe ..
    simp only [ray,depth,duration] at y z b
    omega
  contradiction

theorem current (p : CTS.Program) (e : Nat) : epoch p (date p e)=e := by
  have := TrackFlag.Walk.window p e
  unfold TrackFlag.Walk.finish at *
  exact (within ..).mpr ⟨.inr (by omega),by omega⟩

theorem atTick (p : CTS.Program) (w : Word) (cap t : Nat) :
    hit p ((Queue.code p).row w) cap t=true ↔
      ∃e,t=date p e ∧ valid p e ∧ depth (base p e)≤cap ∧ wins p w e := by
  rw [hit,whenAsked]
  constructor
  · intro h
    split at h
    · rename_i k
      obtain ⟨a,y,b⟩ := k
      refine ⟨_,y,a,b,(matchWord a).mp ?_⟩
      have j := physical p w (epoch p t)
      rw [←y] at j
      exact j.mp h
    contradiction
  rintro ⟨e,rfl,a,b,h⟩
  rw [current,if_pos ⟨a,rfl,b⟩]
  exact (physical ..).mpr ((matchWord a).mpr h)

end Rule30.TrackPairRead.Snapshot
