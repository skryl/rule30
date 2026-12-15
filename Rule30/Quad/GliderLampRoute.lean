import Rule30.Quad.GliderLampPlug

/-! An arbitrary valid arithmetic and lookup program ends at the
FastReturn receiver. The adapter and the receiver depend only on
the prescribed duration. They do not use the result. -/
namespace Rule30.Quad.Glider.Lamp
open Ruler (frame add origin)
open Packet
open Courier (Below)
open FastReturn (alarm)
open ReturnMemory (destination reverseAt)
open Branch (Program valid output)

def handover (t : Nat) := t+28
def hops (t : Nat) := 5*handover t+34
def finish (t : Nat) := handover t+10*hops t
def port (t : Nat) : Int := 6*↑(hops t)+8-↑t

def feed (t : Nat) : Row := fun i =>
  reverseAt (FastReturn.rail destination (hops t)) (port t-8-i).toNat

def receiver (t : Nat) := insert (port t-7) (feed t)

theorem contact {x : Row} {t : Nat} {b : Bool}
    (a : Table.Port (frame x t) (port t) b) (h : Below (frame x t) (receiver t) (port t)) :
    let j : Int := 6*↑(hops t)+8
    ReturnMemory.Out (run x (t+8)) j (!b) ∧
    Motion.Left (run x (t+8)) j (reverseAt (FastReturn.rail destination (hops t))) := by
  have p : Table.Port (frame x t) (port t-7+7) b := by rwa [Int.sub_add_cancel]
  have q : Below (frame x t) (receiver t) (port t-7+7) := by rwa [Int.sub_add_cancel]
  have u := packed p q
  have f := emission u
  have z := bottom u (q.mono (by omega))
  rw [←add] at z f
  constructor
  · apply ready
    intro i e
    have g := f i e
    rw [frame,show port t-7+↑i+↑(t+8:Nat)=6*↑(hops t)+8+1+↑i by unfold port;omega] at g
    exact g
  intro i
  have g := z (port t-8-↑i) (by omega)
  rw [frame,feed,show port t-8-↑i+↑(t+8:Nat)=6*↑(hops t)+8-↑i by unfold port;omega,
    show (port t-8-(port t-8-↑i)).toNat=i by omega] at g
  exact g

theorem landed {x : Row} {t : Nat} {b : Bool}
    (a : Table.Port (frame x t) (port t) b) (h : Below (frame x t) (receiver t) (port t)) :
    FastReturn.Ready (run x (handover t)) (hops t) b := by
  obtain ⟨p,q⟩ := contact a h
  have g := p.bend q
  rw [←run_add,show t+8+20=handover t by rfl,Int.add_sub_cancel,Bool.not_not] at g
  exact ⟨g.1,g.2⟩

def lay (j : Int) (y : Row) : Program → Row
  | [] => y
  | o::w => o.place j (lay (j-o.width) y w)

def source (w : Program) := port (Branch.ticks w) + ↑(Branch.width w)
def seed (w : Program) (q : Bool) : Row := fun i =>
  if i<source w then lay (source w) (receiver (Branch.ticks w)) w i
  else if i<source w+42 then (Table.mark q).testBit (i-source w).toNat else false

theorem runProgram {x y : Row} {j : Int} {w : Program} {q : Bool}
    (h : Below x (lay j y w) j) (p : Table.Port x j q) (v : valid q w) :
    Table.Port (frame x (Branch.ticks w)) (j-Branch.width w) (output q w) ∧
    Below (frame x (Branch.ticks w)) y (j-Branch.width w) := by
  induction w generalizing x j q with
  | nil => rw [Branch.ticks,Branch.width,output,origin,Int.natCast_zero,Int.sub_zero];exact ⟨p,h⟩
  | cons o w ih =>
    rw [lay] at h
    rw [valid] at v
    obtain ⟨a,b⟩ := o.go h p v.1
    rw [Branch.ticks,Branch.width,output,add,show j-↑(o.width+Branch.width w:Nat)=j-o.width-Branch.width w by omega]
    exact ih b a v.2

theorem initial (w : Program) (q : Bool) : Table.Port (seed w q) (source w) q ∧
    Below (seed w q) (lay (source w) (receiver (Branch.ticks w)) w) (source w) := by
  constructor
  · intro i e
    have z : Table.span q≤42 := by cases q <;> decide
    rw [seed,if_neg (by omega),if_pos (by omega),show (source w+↑i-source w).toNat=i by omega]
  intro i e
  rw [seed,if_pos e]

theorem reaches {w : Program} {q : Bool} (v : valid q w) :
    FastReturn.Ready (run (seed w q) (handover (Branch.ticks w))) (hops (Branch.ticks w)) (output q w) := by
  have z := runProgram (initial w q).2 (initial w q).1 v
  rw [source,Int.add_sub_cancel] at z
  exact landed z.1 z.2

theorem reports {w : Program} {q : Bool} (v : valid q w) (t : Nat) :
    alarm.fires (run (seed w q) t) ↔
      finish (Branch.ticks w)≤t ∧ (t-finish (Branch.ticks w))%17=0 ∧ output q w=true := by
  have z := reaches v
  unfold finish
  rw [show hops (Branch.ticks w)=5*handover (Branch.ticks w)+33+1 by unfold hops;omega] at z ⊢
  exact FastReturn.handoff z (by omega) t

theorem detects {w : Program} {q : Bool} (v : valid q w) :
    alarm.eventually (seed w q) ↔ output q w=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((reports v t).mp h).2.2
  exact fun h => ⟨finish (Branch.ticks w),(reports v _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

end Rule30.Quad.Glider.Lamp
