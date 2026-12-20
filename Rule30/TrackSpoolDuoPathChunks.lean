import Rule30.TrackSpoolDuoPath

/-! Keep the descendants of each original symbol in their
own chunk. The side bit marks original symbols after the
separator. This bit never depends on a branch result. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 320000

abbrev Chunk (n : Nat) := Bool × Tape n
abbrev Layout (n : Nat) := List (Chunk n)

variable {n : Nat} (p : Program (Fin n)) {m : Mode} {b : Bool}
  {v u : Layout n}

def flat (v : Layout n) := v.flatMap Prod.snd

def Side (b : Bool) (v : Layout n) := ∀t∈v,t.1=b
def Valid (v : Layout n) :=
  ∃l r t,v=l++(false,t)::r ∧ Side false l ∧ Side true r ∧ Clear (flat l) ∧ Clear (flat r)

def flow (m : Mode) (q : Bool) : Layout n → Layout n
  | [] => []
  | (b,u)::v => (b,pass p m q u)::flow m (carry (Twin.controller p) q u) v

def release (g : Bool) (t : Chunk n) :=
  (t.1,pass p ⟨.broadcast,g⟩ (t.1 && g) t.2)
def send (g : Bool) (v : Layout n) := v.map (release p g)

theorem flatAppend (u v : Layout n) : flat (u++v)=flat u++flat v := by
  rw [flat,List.flatMap_append];rfl

theorem flatCons (b : Bool) (t : Tape n) (v : Layout n) : flat ((b,t)::v)=t++flat v := by
  rw [flat,List.flatMap_cons];rfl

theorem flowAppend (m : Mode) (q : Bool) (u v : Layout n) :
    flow p m q (u++v)=flow p m q u ++ flow p m (carry (Twin.controller p) q (flat u)) v := by
  induction u generalizing q with
  | nil => rfl
  | cons h u ih =>
    obtain ⟨b,t⟩ := h
    rw [List.cons_append,flow,flow,List.cons_append,flatCons,carryAppend,ih]

theorem flowFlat (m : Mode) (q : Bool) (u : Layout n) :
    flat (flow p m q u)=pass p m q (flat u) := by
  induction u generalizing q with
  | nil => rfl
  | cons h u ih =>
    obtain ⟨b,t⟩ := h
    rw [flow,flatCons,ih,flatCons]
    simp only [pass,walkAppend]

theorem sideCons {t : Chunk n} :
    Side b (t::v) ↔ t.1=b ∧ Side b v := by simp [Side]

theorem flowSide (m : Mode) (q : Bool) (h : Side b v) : Side b (flow p m q v) := by
  induction v generalizing q with
  | nil => exact h
  | cons t v ih =>
    obtain ⟨k,t⟩ := t
    rw [flow,sideCons]
    exact ⟨(sideCons.mp h).1,ih _ (sideCons.mp h).2⟩

theorem flowValid (m : Mode) (q : Bool) (h : Valid v) : Valid (flow p m q v) := by
  obtain ⟨l,r,t,rfl,a,b,c,d⟩ := h
  rw [flowAppend,flow]
  exact ⟨_,_,_,rfl,flowSide p m q a,flowSide p m _ b,by rw [flowFlat];exact clearPass p m q c,
    by rw [flowFlat];exact clearPass p m _ d⟩

theorem sendSide (g : Bool) (h : Side b v) : Side b (send p g v) := by
  intro t e
  obtain ⟨s,k,rfl⟩ := List.mem_map.mp e
  exact h s k

theorem sendClear (g : Bool) (h : Clear (flat v)) : Clear (flat (send p g v)) := by
  induction v with
  | nil => exact h
  | cons a v ih =>
    obtain ⟨b,t⟩ := a
    rw [flatCons,clearAppend] at h
    rw [send,List.map_cons,release,flatCons,clearAppend]
    exact ⟨clearPass p _ _ h.1,ih h.2⟩

theorem sendValid (g : Bool) (h : Valid v) : Valid (send p g v) := by
  obtain ⟨l,r,t,rfl,a,b,c,d⟩ := h
  rw [send,List.map_append,List.map_cons]
  exact ⟨_,_,_,rfl,sendSide p g a,sendSide p g b,sendClear p g c,sendClear p g d⟩

end Rule30.TrackSpool.Duo.Twins.Path
