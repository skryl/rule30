import Rule30.CompassQueueFlareGrowth

/-! All inputs of the growing program. Its first generation is
a list of just two possible nonempty packets. Packet A is 101010.
Packet B is 0100. Their positions modulo four determine the rest. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (plus)

def Quiet (s : Config program) := ¬Halts next target.marked s
def row (j : Nat) (w : Word) : Config program := ⟨⟨j%4,by change j%4<4;omega⟩,w⟩
def packet (a : Bool) := if a then out else flag true

def flat : Word → Word
  | [] => []
  | a::v => packet a++flat v

def picked (j : Nat) (b : Bool) : Word :=
  if b then if j%4=0 then [true] else if j%4=1 then [false] else [] else []

def packets (j : Nat) : Word → Word
  | [] => []
  | b::w => picked j b ++ packets (j+1) w

def Seen (m j : Nat) : Word → Prop
  | [] => False
  | b::w => (j%4=m ∧ b=true) ∨ Seen m (j+1) w

theorem flatAppend (u v : Word) : flat (u++v)=flat u++flat v := by
  induction u with
  | nil => simp [flat]
  | cons a u ih => rw [List.cons_append,flat,flat,ih,List.append_assoc]

theorem named (j : Nat) (w : Word) (a : Bool) :
    a∈packets j w ↔ Seen (if a then 0 else 1) j w := by
  induction w generalizing j with
  | nil => simp [packets,Seen]
  | cons b w ih =>
    rw [packets,List.mem_append,Seen,ih]
    have z : a∈picked j b ↔ j%4=(if a then 0 else 1) ∧ b=true := by
      unfold picked
      split
      · split
        · cases a <;> simp_all
        split <;> cases a <;> simp_all
      simp_all
    rw [z]

theorem nextQuiet (s : Config program) :
    Quiet s ↔ ¬target.marked s ∧ Quiet (next s) := by
  constructor
  · exact fun h => ⟨fun g => h ⟨0,g⟩,fun ⟨n,g⟩ => h ⟨n+1,g⟩⟩
  rintro ⟨g,h⟩ ⟨n,z⟩
  cases n
  · exact g z
  exact h ⟨_,z⟩

theorem later {s : Config program} (h : Quiet s) (n : Nat) :
    Quiet (iterateSource next s n) :=
  fun ⟨i,g⟩ => h ⟨n+i,by rw [plus];exact g⟩

theorem vacant (j : Nat) : Quiet (row j []) :=
  fun ⟨i,g⟩ => Queue.silent (p:=target) (c:=row j []) rfl i g

theorem modRow {i j : Nat} (w : Word) (e : i%4=j%4) : row i w=row j w := by
  unfold row
  congr 1
  apply Fin.ext
  exact e

theorem nextRow (j : Nat) (b : Bool) (w : Word) :
    next (row j (b::w))=row (j+1) (w++flat (picked j b)) := by
  cases b
  · simp [next,row,picked,flat,program]
  simp [next,row,picked,program]
  split
  · simp [flat,packet]
  split <;> simp [flat,packet]

theorem first (j : Nat) (b : Bool) (w : Word) :
    target.marked (row j (b::w)) ↔ j%4=3 ∧ b=true := by
  constructor
  · exact fun h => ⟨congrArg Fin.val h.1,Option.some.inj h.2⟩
  rintro ⟨e,rfl⟩
  exact ⟨Fin.ext e,rfl⟩

theorem pass (j : Nat) (w v : Word) :
    Quiet (row j (w++v)) ↔ ¬Seen 3 j w ∧
      Quiet (row (j+w.length) (v++flat (packets j w))) := by
  induction w generalizing j v with
  | nil => simp [Seen,packets,flat]
  | cons b w ih =>
    rw [List.cons_append,nextQuiet,first,nextRow,List.append_assoc,ih,
      packets,flatAppend,Seen,List.append_assoc,List.length_cons,
      show j+1+w.length=j+(w.length+1) by omega]
    exact ⟨fun ⟨a,c,d⟩ => ⟨fun h => h.elim a c,d⟩,
      fun ⟨h,d⟩ => ⟨fun a => h (.inl a),fun c => h (.inr c),d⟩⟩

theorem generation (j : Nat) (w : Word) :
    Quiet (row j w) ↔ ¬Seen 3 j w ∧ Quiet (row (j+w.length) (flat (packets j w))) := by
  simpa using pass j w []

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
