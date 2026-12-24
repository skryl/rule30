import Rule30.BobbinLogicReturnCyclerTwinPulseRepeat
import Rule30.BobbinLogicReturnCyclerRelayHeadLocal

/-! Two adjacent high bits at the running queue head. This test can
start with the initial command and requires no phase or sweep index. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
open HiddenTile.Ivy.Fifo (Word line)
open Reel (ticks)
open Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
  (Double Recurs Isolated clear interval)
set_option Elab.async false

def safe (s : State) := s.ones≠[] ∧ 4∉s.ones
def low (v : Tape) := ∀d∈v,d=0 ∨ d=1 ∨ d=2

theorem absentLabel (w : Word) : (4:Digit)∉wire w := by
  rw [wire,List.mem_map]
  rintro ⟨b,_,h⟩
  cases b <;> contradiction

theorem safeWord (q : Digit) (y : Nat) (w : Word) :
    safe ⟨q,ticks 2 (y+1) ++ wire w⟩ := by
  have e : (4:Digit)∉ticks 2 (y+1) := by simp [tickMap]
  simp [safe,e,absentLabel,tickMap]

theorem preserve {v : Tape} (h : low v) :
    (send 0 v).write=0 ∧ low (send 0 v).ones ∧ (send 0 v).ones.length=v.length := by
  induction v with
  | nil => exact ⟨rfl,fun _ h => by contradiction,rfl⟩
  | cons x v ih =>
    have t := ih (fun d i => h d (List.mem_cons_of_mem _ i))
    have g : next 0 x=0 ∧ ∃d,put 0 x=[d] ∧ (d=0 ∨ d=1 ∨ d=2) := by
      rcases h x (by simp) with rfl|rfl|rfl
      · exact ⟨rfl,0,rfl,.inl rfl⟩
      · exact ⟨rfl,2,rfl,.inr (.inr rfl)⟩
      exact ⟨rfl,1,rfl,.inr (.inl rfl)⟩
    obtain ⟨a,d,r,b⟩ := g
    rw [send.cons,a,r]
    refine ⟨t.1,?_,by simp [pre,t.2.2]⟩
    intro e i
    rcases List.mem_cons.mp i with rfl|i
    · exact b
    exact t.2.1 e i

theorem remains {v : Tape} (g : v≠[]) (h : low v) (i : Nat) :
    safe (turns ⟨0,v⟩ i) := by
  induction i generalizing v with
  | zero =>
    refine ⟨g,fun i => ?_⟩
    rcases h 4 i with s|s|s <;> contradiction
  | succ i ih =>
    obtain ⟨w,r,l⟩ := preserve h
    have t : turn ⟨0,v⟩=⟨0,(send 0 v).ones⟩ :=
      congrArg (fun q => State.mk q (send 0 v).ones) w
    rw [Nat.add_comm,turns.add,show turns ⟨0,v⟩ 1=turn ⟨0,v⟩ from rfl,t]
    exact ih (by rw [←List.length_pos_iff,l,List.length_pos_iff]; exact g) r

theorem parked (y : Nat) (w : Word) (i : Nat) :
    safe (turns (result 0 y w) i) := by
  apply remains
  · simp [tickMap]
  intro d h
  rcases List.mem_append.mp h with h|h
  · rw [tickMap] at h
    have z := (List.mem_replicate.mp h).2
    exact .inr (.inl z)
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b
  · exact .inl rfl
  exact .inr (.inr rfl)

theorem safeHold {p : List Nat} {n : Nat} (h : picked p n false)
    (y : Nat) (ns : List Nat) (i : Nat) :
    safe (turns (initial y (p++n::ns)) i) := by
  induction p generalizing i with
  | nil =>
    match i with
    | 0 => exact safeWord _ _ _
    | 1 =>
      change safe (turn (initial y (n::ns)))
      rw [first]
      exact safeWord _ _ _
    | i+2 =>
      rw [List.nil_append,Nat.add_comm,turns.add,step,h.2]
      exact parked _ _ _
  | cons k p ih =>
    rw [List.cons_append]
    match i with
    | 0 => exact safeWord _ _ _
    | 1 =>
      change safe (turn (initial y (k::(p++n::ns))))
      rw [first]
      exact safeWord _ _ _
    | i+2 =>
      rw [Nat.add_comm,turns.add,quiet _ _ _ (h.1 k (by simp))]
      exact ih ⟨fun d r => h.1 d (List.mem_cons_of_mem _ r),h.2⟩ i

theorem isolatedMap {v : Tape} (e : (4:Digit)∉v) (f : Digit → Word)
    (h : ∀d : Digit,d≠4 → Isolated (f d)) : Isolated (v.flatMap f) := by
  induction v with
  | nil => exact True.intro
  | cons d v ih =>
    rw [List.flatMap_cons]
    exact (h d (fun r => e (by rw [r];simp))).join (ih (fun g => e (List.mem_cons_of_mem _ g)))

theorem initialClean (y : Nat) (ns : List Nat) : Isolated (literal y ns) := by
  rw [literal,Energy.literal]
  apply Isolated.join
  · apply isolatedMap (safeWord 1 y (queue ns)).2
    intro d g
    rcases (show ∀d : Digit,d≠4 → d=0 ∨ d=1 ∨ d=2 ∨ d=3 by decide) d g
      with rfl|rfl|rfl|rfl <;> simp [Gate.slot,Isolated]
  exact ⟨fun g => by contradiction,True.intro⟩

theorem childrenClean {v : Tape} (e : (4:Digit)∉v) : Isolated (children v) := by
  apply isolatedMap e
  intro d g
  rcases (show ∀d : Digit,d≠4 → d=0 ∨ d=1 ∨ d=2 ∨ d=3 by decide) d g
    with rfl|rfl|rfl|rfl <;> simp [birth,Isolated,P,X,Y]
  exact ⟨fun g => by contradiction,True.intro⟩

theorem noAlarm {p : List Nat} {n : Nat} (h : picked p n false)
    (y : Nat) (ns : List Nat) (t : Nat) : ¬Double (literal y (p++n::ns)) t := by
  let w := literal y (p++n::ns)
  have g (i : Nat) : safe (read w (stamp w i)) := by
    rw [Fifo.exact]
    unfold w
    rw [install]
    exact safeHold h y ns i
  have up (i : Nat) : stamp w i<stamp w (i+1) := by
    rw [stamp]
    apply Nat.lt_add_of_pos_right
    apply List.length_pos_iff.mpr
    intro e
    have j := (g i).1
    rw [read,e] at j
    exact j rfl
  obtain ⟨i,a,b⟩ := interval (stamp w) up (t:=t) (Nat.zero_le _)
  apply clear (s:=stamp w i) _ a b
  cases i with
  | zero => exact initialClean y _
  | succ i =>
    rw [stamp,produced]
    exact childrenClean (g i).2

theorem signal {p : List Nat} {n : Nat} (h : picked p n true)
    (y : Nat) (ns : List Nat) : Recurs (literal y (p++n::ns)) := by
  let w := literal y (p++n::ns)
  intro j
  let t := 2*p.length+2+period true*j
  have r : read w (stamp w t)=⟨4,row true j y (queue ns)⟩ := orbit h y ns j
  have a : ∃v,row true j y (queue ns)=ticks 1 j ++ [0] ++ v := by
    rw [row,Action.rep,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := a
  have u : ∃v,(read w (stamp w (t+1))).ones=ticks 1 j ++ [4] ++ v := by
    have p : send 4 (ticks 1 j)=⟨4,ticks 1 j⟩ := by rw [tickMap]; exact Drift.first j
    rw [stamp,generation,r,e,turn,send.append,send.append,p]
    exact ⟨(send 4 v).ones,by simp [pre,show send 4 [0]=⟨4,[4]⟩ from rfl]⟩
  obtain ⟨z,f⟩ := u
  let start := stamp w (t+1+1)
  let part := children (ticks 1 j) ++ [false,false]
  have b : line source w start=part ++ (true::true::false::children z) := by
    rw [show start=stamp w (t+1+1) from rfl,stamp,produced,f]
    simp only [part,children,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
    rfl
  have size (m : Nat) : (children (ticks 1 m)).length=5*m := by
    induction m with
    | zero => rfl
    | succ k ih =>
      change (birth 1 ++ children (ticks 1 k)).length=_
      rw [List.length_append,ih,Nat.mul_succ]
      exact Nat.add_comm _ _
  refine ⟨start+part.length,?_,_,sweep b⟩
  rw [show part.length=(children (ticks 1 j)).length+2 from List.length_append,size]
  omega

theorem alarm {p : List Nat} {n : Nat} {b : Bool} (h : picked p n b)
    (y : Nat) (ns : List Nat) :
    (∃t,Double (literal y (p++n::ns)) t) ↔ b=true := by
  cases b
  · exact ⟨fun ⟨t,r⟩ => (noAlarm h y ns t r).elim,fun g => by contradiction⟩
  obtain ⟨t,_,a⟩ := signal h y ns 0
  exact ⟨fun _ => rfl,fun _ => ⟨t,a⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
