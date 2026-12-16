import Rule30.ForwardLoomBraidBell110SwitchCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Holly (batch guard command)
open Cert (asOps spacer)

def approach (x : Row) := view (run x 68971) 437
def arm (z : Row) := Holly.Home.arm 5785 (Holly.Home.tail (lift previous) z)
def final (o : Cmd) (z : Row) :=
  (op o).load (Bell110.send.load (Bell110.receive.load (outward.load
    (batch Holly.Home.send (spacer.load (arm z))))))

theorem flatten (ks : Holly.Code) (y : Row) :
    batch (ks.flatMap Holly.cmds) y=Holly.load ks y := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,←Cert.batch,asOps,List.map_append,Cert.cat]
    change Cert.control (asOps (Holly.cmds k)) (Cert.control (asOps _) y)=_
    rw [Cert.batch,Cert.batch,ih]
    rfl

theorem flattened (u v : List Nat) (y : Row) :
    batch (u++v) y=batch u (batch v y) := by
  induction u with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,batch,batch,ih]

theorem scriptSafe : script.all guard=true := by
  have p (ks : Holly.Code) : (ks.flatMap Holly.cmds).all guard=true := by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.flatMap_cons,List.all_append,Holly.safe,ih];rfl
  rw [script,List.all_append,Holly.Home.incoming,p]
  rfl

theorem split : lead++last=script := List.take_append_drop _ _

theorem sides : lead.all guard=true ∧ last.all guard=true := by
  have e := scriptSafe
  rwa [←split,List.all_append,Bool.and_eq_true] at e

theorem programSafe (o : Cmd) : Cert.Safe (program o) := by
  have s : Cert.Safe [op o,Bell110.send,Bell110.receive,outward] := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact safe _
    · exact Bell110.safeSend
    · exact Bell110.safeReceive
    exact safeOut
  have g : Cert.Safe [spacer] := by
    intro v h
    rw [List.mem_singleton] at h
    rw [h]
    exact Cert.spacerSafe
  exact (((Cert.batchSafe sides.2).add s).add (Cert.batchSafe Holly.Home.outgoing)).add g

theorem endWord (u : Row) : Has (arm u) (-60) 60 Cert.finish := by
  have h : ∀i : Fin 60,Cert.finish.testBit i.val=Holly.Home.low (-60+↑i.val) := by decide +kernel
  intro i l
  rw [arm,Holly.Home.arm,if_neg (by unfold Holly.Home.rail;omega)]
  exact h ⟨i,l⟩

theorem commands {x y : Row} {ks : List Nat} (a : ks.all guard=true)
    (h : LeftEq x (batch ks y)) :
    LeftEq (view (run x (13*ks.length)) (-6*↑ks.length)) y := by
  induction ks generalizing x with
  | nil =>
    intro i l
    simpa [view,run] using (show x i=y i from h i l)
  | cons k ks ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    have r := (readied (Holly.shielded a.1) (y:=batch ks y) h).2
    have v := ih a.2 r
    have w : (command k).turn x=view (run x 13) (-6) := by
      funext j
      change run x 13 (j+13-19)=run x 13 (-6+j)
      congr 1;omega
    rw [w,view_run,←run_add] at v
    intro i l
    have z := v _ l
    rw [view,view,show 13+13*ks.length=13*(k::ks).length by rw [List.length_cons];omega,
      show (-6:Int)+(-6*↑ks.length+i)= -6*↑(k::ks).length+i by rw [List.length_cons];omega] at z
    exact z

theorem ready {x y : Row} {s : Phase} {o : Cmd} (h : Round x o s y) :
    LeftEq (approach x) (batch last (suffix o y)) := by
  have r : LeftEq (Cert.readyRow x) (batch script (suffix o y)) := by
    rw [script,flattened,flatten]
    exact h.flight.launching.receive.1
  rw [←split,flattened] at r
  have c := commands sides.1 r
  rw [size,Cert.atReady,view_run,←run_add] at c
  intro j l
  have eq := c _ l
  rw [view,view,show (4799:Int)+(-6*↑(727:Nat)+j)=437+j by omega] at eq
  exact eq

theorem preloaded {y z : Row} (o : Cmd) (h : LeftEq y (fixed z)) :
    LeftEq (suffix o y) (final o z) := by
  have p : LeftEq (Holly.Home.Launch (arm z))
      (batch Holly.Home.send (spacer.load (arm z))) := by
    intro i g
    exact Holly.Home.batchSame _ Holly.Home.outgoing g
      (fun j _ r => Cert.padding (arm z) j r)
  apply Cert.equalOp (safe o)
  apply Cert.equalOp Bell110.safeSend
  exact h.trans (Cert.equalOp Bell110.safeReceive (Cert.equalOp safeOut p))

theorem prepared {x y z : Row} {s : Phase} {o : Cmd} (h : Round x o s y)
    (p : LeftEq y (fixed z)) :
    LeftEq (approach x) (Cert.control (program o) (arm z)) := by
  rw [program,Cert.cat,Cert.cat,Cert.cat,Cert.batch,Cert.batch]
  apply (ready h).trans
  intro i l
  apply Holly.Home.batchSame _ sides.2 l
  exact fun j _ r => preloaded o p j r

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
