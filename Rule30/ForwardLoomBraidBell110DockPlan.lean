import Rule30.ForwardLoomBraidBell110DockControl

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

/-! The program at the landing port contains the return
commands and the beginning of the next launch. The final
sixty cells are fixed by the next stock strip. -/

def returnTape := Home.tail (lift previous) (inward.load (supply latch 0))
def armTape := Home.arm 5785 returnTape

theorem batchSafe {ks : List Nat} (h : ks.all Holly.guard=true) : Safe (asOps ks) := by
  intro o l
  obtain ⟨k,e,rfl⟩ := List.mem_map.mp l
  exact Holly.shielded (List.all_eq_true.mp h k e)

theorem Safe.add {a b : List Op} (l : Safe a) (r : Safe b) : Safe (a++b) := by
  intro k u
  exact (List.mem_append.mp u).elim (l k) (r k)

theorem keySafe (ks : Holly.Code) : Safe (keys ks) := by
  induction ks with
  | nil => simp [Safe,keys]
  | cons k ks ih =>
    rw [keys,List.flatMap_cons]
    exact (batchSafe (Holly.safe k)).add ih

theorem spacerSafe : spacer.Safe :=
  ⟨by decide,by decide,by decide +kernel⟩

theorem safe : Safe program := by
  have s : Safe [inward,Bell110.send,Bell110.receive,outward] := by
    intro o h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact safeIn
    · exact Bell110.safeSend
    · exact Bell110.safeReceive
    exact safeOut
  have g : Safe [spacer] := by
    intro o h
    have := List.mem_singleton.mp h
    rw [this]
    exact spacerSafe
  exact ((((batchSafe Home.incoming).add (keySafe _)).add s).add (batchSafe Home.outgoing)).add g

theorem cat (a b : List Op) (y : Row) :
    control (a++b) y=control a (control b y) := by
  induction a with
  | nil => rfl
  | cons o os ih =>
    rw [List.cons_append,control,control,ih]

theorem batch (ks : List Nat) (y : Row) : control (asOps ks) y=Holly.batch ks y := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (Holly.command k).load (control (asOps ks) y)=_
    rw [ih]
    rfl

theorem key (ks : Holly.Code) (y : Row) : control (keys ks) y=Holly.load ks y := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [keys,List.flatMap_cons,cat,batch,←show keys ks=List.flatMap _ ks from rfl,ih]
    rfl

theorem padding (y : Row) : LeftEq (Home.cold y) (spacer.load y) := by
  have a : LeftEq (Home.cold y) (Home.cold y) := fun _ _ => rfl
  have b : LeftEq (spacer.turn (Home.cold y)) y := by
    intro j h
    change run (Home.cold y) 640 (j+640-1280)=_
    rw [show j+640-1280= -640+j by omega]
    exact Home.preserved a j h
  obtain ⟨p,r⟩ := Routing.Op.ready spacerSafe y
  intro i g
  apply Routing.Op.recover spacerSafe (Home.zeros a) p ((b.trans r.symm).pins (-i).toNat) i _ g
  omega

theorem equalOp {o : Op} {a b : Row} (s : o.Safe) (h : LeftEq a b) :
    LeftEq (o.load a) (o.load b) := by
  intro i l
  apply Twig.opSame s l
  exact fun j _ u => h j u

theorem installed : LeftEq returnTape (control program armTape) := by
  have p : LeftEq (Home.cold armTape) (spacer.load armTape) := padding armTape
  have z : LeftEq (Home.Launch armTape) (Holly.batch Home.send (spacer.load armTape)) := by
    intro i h
    exact Home.batchSame _ Home.outgoing h (fun j _ r => p j r)
  have a := Bell110Dock.control.trans
    (equalOp Bell110.safeSend (equalOp Bell110.safeReceive (equalOp safeOut z)))
  have b := equalOp safeIn a
  rw [program,cat,cat,cat,cat,batch,key,batch]
  intro i l
  apply Home.batchSame _ Home.incoming l
  intro j _ u
  apply Home.loadSame _ u
  exact fun v _ g => b v g

theorem endWord : Has armTape (-60) 60 finish := by
  have h : ∀i : Fin 60,finish.testBit i.val=Home.low (-60+↑i.val) := by decide +kernel
  intro i l
  rw [armTape,Home.arm,if_neg (by unfold Home.rail;omega)]
  exact h ⟨i,l⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
