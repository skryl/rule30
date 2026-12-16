import Rule30.TagRelayApexBobbinNandRead

/-! A Simulation for individual cyclic-tag commands. Each block
starts two ticks before the new packet. This leaves exactly the
two final zero deletions before the horizontal empty detector fires. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word config line)
open ForwardLoom.Bobbin (source)
set_option maxHeartbeats 3000000

def zeros : Word := [false,false]

theorem short (i : Nibble) (h : i∈active) : block i=zeros ↔ i=5 := by
  decide +revert +kernel

theorem long (a b : Bool) : initial a b≠zeros := by decide +revert +kernel

inductive Frame (x : Row) : Word → Nat → Prop where
  | opening {a b : Bool} (g : Dock x a b) : Frame x (initial a b) 466
  | running {i : Nibble} (g : Prepared (run x 2) i) (h : i∈active)
      (q : ∀t,t<2 → ¬detector.fires (run x t)) : Frame x (block i) visit

variable {x : Row} {w : Word} {T : Nat} {a b : Bool}

theorem Frame.length (f : Frame x w T) : 5≤T := by cases f <;> decide

theorem Frame.view (f : Frame x w T) (j : Fin 5) :
    decode (run x j.val)=config source w j.val := by
  cases f with
  | opening g => exact read_open g j
  | running g h _ => exact read_block g h j

theorem Frame.endAt (f : Frame x w T) (j : Fin 5) :
    line source w j.val=[] ↔ w=zeros ∧ 2≤j.val := by
  cases f with
  | @opening a b _ => exact iff_of_false ((opened a b).2.2 j) (fun h => long a b h.1)
  | @running i _ h _ => rw [short i h];exact (closed i h).2.2.2 j

theorem Frame.fires (f : Frame x w T) (k : Nat) (u : k<T) :
    detector.fires (run x k) ↔ w=zeros ∧ k=2 := by
  cases f with
  | @opening a b g =>
    rw [timed g]
    exact iff_of_false (by rintro ⟨n,d,_⟩;omega) (fun h => long a b h.1)
  | @running i g h q =>
    rw [short i h]
    by_cases p : k<2
    · exact iff_of_false (q _ p) (by omega)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    rw [run_add,recurring g]
    constructor
    · rintro ⟨n,rfl,e⟩
      have r : n=0 := by unfold visit at u;omega
      subst n
      exact ⟨e,rfl⟩
    rintro ⟨e,l⟩
    exact ⟨0,by omega,e⟩

theorem Frame.continue (f : Frame x w T) (p : w≠zeros) :
    ∃v,config source w 5=CTS.initial source v ∧ Frame (run x T) v visit := by
  cases f with
  | @opening a b g =>
    have h := opened a b
    refine ⟨_,h.2.1,.running ?_ h.1 ?_⟩
    · rw [←run_add];exact accepted g
    intro t l e
    rw [←run_add,timed g] at e
    obtain ⟨n,d,_⟩ := e
    omega
  | @running i g h q =>
    have u := closed i h
    have s : i≠5 := fun v => p ((short i h).mpr v)
    refine ⟨_,u.2.2.1 s,.running ?_ u.1 ?_⟩
    · rw [←run_add,Nat.add_comm,run_add]
      exact ready g 1
    intro t l e
    rw [←run_add,show visit+t=2+(visit+t-2) by unfold visit;omega,run_add,recurring g] at e
    obtain ⟨n,d,_⟩ := e
    unfold visit at d
    omega

/-- The opening takes 466 ticks. Thereafter each block takes 17,552.
The first four deletions in a block each have duration one. -/
def Holds (c : CTS.Config source) (y : Row) :=
  ∃x w T,∃j : Fin 5,Frame x w T ∧ c=config source w j.val ∧ y=run x j.val ∧
    (w=zeros → j.val≤2)

theorem readout {c : CTS.Config source} (h : Holds c x) : decode x=c := by
  obtain ⟨y,w,L,j,g,rfl,rfl,_⟩ := h
  exact g.view j

theorem tells {c : CTS.Config source} (h : Holds c x) :
    detector.fires x ↔ CTS.halted c := by
  obtain ⟨y,w,L,j,g,rfl,rfl,u⟩ := h
  change _ ↔ line source w j.val=[]
  rw [g.endAt j,g.fires j.val (by have := g.length;omega)]
  exact and_congr_right fun p => by have := u p;omega

def simulation : Simulation (@CTS.next source) CTS.halted detector where
  Rel := Holds
  finish := by
    intro c y h d
    exact ⟨0,(tells h).mpr d⟩
  advance := by
    rintro _ _ ⟨x,w,T,j,g,rfl,rfl,u⟩ h
    change line source w j.val≠[] at h
    have v : ¬(w=zeros ∧ 2≤j.val) := fun p => h ((g.endAt j).mpr p)
    have l := g.length
    by_cases e : j.val<4
    · refine ⟨1,by decide,⟨x,w,T,⟨j.val+1,by omega⟩,g,
        (config.succ _ _ _).symm,(run_add _ _ _).symm,?_⟩,?_⟩
      · intro d
        have := mt (fun k => And.intro d k) v
        dsimp only
        omega
      intro r z p
      rw [←run_add,g.fires _ (by omega)] at p
      exact v ⟨p.1,by omega⟩
    have a : w≠zeros := fun p => v ⟨p,by omega⟩
    obtain ⟨w',b,d⟩ := g.continue a
    refine ⟨T-j.val,by omega,⟨run x T,w',visit,0,d,?_,?_,by intro;decide⟩,?_⟩
    · rw [←config.succ,show j.val+1=5 by omega,b];rfl
    · rw [←run_add,Nat.add_sub_of_le (by omega)];rfl
    intro r z p
    rw [←run_add,g.fires _ (by omega)] at p
    exact a p.1

theorem starts (g : Dock x a b) : simulation.Rel (CTS.initial source (initial a b)) x :=
  ⟨x,_,_,0,.opening g,rfl,rfl,by intro;decide⟩

theorem correct (g : Dock x a b) :
    Halts CTS.next CTS.halted (CTS.initial source (initial a b)) ↔ detector.eventually x :=
  simulation.correct (starts g)

end Rule30.TagRelay.Apex.Bobbin.Nand
