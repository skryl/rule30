import Rule30.BobbinLogicReturnReusableBanks

/-! Positive exits switch directly between arbitrary test instructions.
The three control words depend on the continuation. Neither input count
is used to produce them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Drift (Sends)
open Stack (Banks)
open Sample (Frame)
set_option Elab.async false

structure Code where
  ctrl : Banks
  x : Kind
  y : Kind

def Code.frame (a : Code) : Frame :=
  ⟨0,a.ctrl.front,word a.x,a.ctrl.center,word a.y,a.ctrl.back⟩

def Code.load (a : Code) := a.frame.load

def ordinary (a : Banks) : Code := ⟨a,.ordinary,.ordinary⟩

theorem ordinary_eq (a : Banks) (x y : Nat) :
    (ordinary a).load x y=Stack.run a (Stack.count x) (Stack.count y) := rfl

def front : Tape := List.replicate 55 0
def back : Tape := List.replicate 56 0
def input := first false 0++front
def output := first true 0++back

def left (a : Code) : Code :=
  ⟨⟨part false 0 4 front (enter++route a.x) a.ctrl.front,
    part true 2 1 (leave++route a.x) (4::rest++route a.y) a.ctrl.center,
    part true 1 0 (4::rest++route a.y) back a.ctrl.back⟩,.active,.standby true⟩

def right (a : Code) : Code :=
  ⟨⟨part false 0 4 front (rest++route a.x) a.ctrl.front,
    part false 4 4 (rest++route a.x) (enter++route a.y) a.ctrl.center,
    part true 2 0 (leave++route a.y) back a.ctrl.back⟩,.standby false,.active⟩

theorem left_read (a : Code) (x y : Nat) :
    Sends input ((left a).load (x+1) y).ones output (a.load x y).ones := by
  have h := deliver (b:=false) (p:=0) (q:=4) (x:=front) (y:=enter++route a.x) a.ctrl.front
    (by rw [List.length_append,length];rfl)
  have m := deliver (b:=true) (p:=2) (q:=1) (x:=leave++route a.x) (y:=4::rest++route a.y)
    a.ctrl.center (by simp only [List.length_append,List.length_cons,length];rfl)
  have b := deliver (b:=true) (p:=1) (q:=0) (x:=4::rest++route a.y) (y:=back) a.ctrl.back
    (by simp only [List.length_append,List.length_cons,length];rfl)
  exact (((h.join (active a.x (Stack.count x))).join m).join
    (carry true a.y (Stack.count y))).join b

theorem right_read (a : Code) (x y : Nat) :
    Sends input ((right a).load x (y+1)).ones output (a.load x y).ones := by
  have h := deliver (b:=false) (p:=0) (q:=4) (x:=front) (y:=rest++route a.x) a.ctrl.front
    (by rw [List.length_append,length];rfl)
  have m := deliver (b:=false) (p:=4) (q:=4) (x:=rest++route a.x) (y:=enter++route a.y)
    a.ctrl.center (by simp only [List.length_append,length];rfl)
  have b := deliver (b:=true) (p:=2) (q:=0) (x:=leave++route a.y) (y:=back) a.ctrl.back
    (by rw [List.length_append,length];rfl)
  exact (((h.join (carry false a.x (Stack.count x))).join m).join
    (active a.y (Stack.count y))).join b

theorem close {w v : Tape} (g : Sends input w output v) : turns ⟨0,w⟩ 58=⟨0,v⟩ := by
  have k := Scale.closes (p:=0) (q:=0) (i:=input) (a:=w) (by rw [g.1];rfl)
  rw [g.2] at k
  exact k

theorem left_positive (a : Code) (x y : Nat) :
    turns ((left a).load (x+1) y) 58=a.load x y :=
  close (left_read a x y)

theorem right_positive (a : Code) (x y : Nat) :
    turns ((right a).load x (y+1)) 58=a.load x y :=
  close (right_read a x y)

theorem left_idle (a : Code) (y : Nat) : Idle ((left a).load 0 y).ones := by
  change Idle (((((left a).ctrl.front++[])++(left a).ctrl.center)++
    Action.rep (Latch.other true) (Stack.count y))++(left a).ctrl.back)
  simp only [List.append_nil,left]
  exact (((parked _ _ _ _ _ _).append (parked _ _ _ _ _ _)).append
    (Latch.other_idle true _)).append (parked _ _ _ _ _ _)

theorem right_idle (a : Code) (x : Nat) : Idle ((right a).load x 0).ones := by
  change Idle (((((right a).ctrl.front++Action.rep (Latch.other false) (Stack.count x))++
    (right a).ctrl.center)++[])++(right a).ctrl.back)
  simp only [List.append_nil,right]
  exact (((parked _ _ _ _ _ _).append (Latch.other_idle false _)).append
    (parked _ _ _ _ _ _)).append (parked _ _ _ _ _ _)

theorem left_present (a : Code) : (left a).frame.present=true := by
  rw [Frame.present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff,List.append_eq_nil_iff]
  exact fun h => present (p:=0) (q:=4) (x:=front) (y:=enter++route a.x) (w:=a.ctrl.front)
    (by rw [List.length_append,length];rfl) (by decide) h.1.1

theorem right_present (a : Code) : (right a).frame.present=true := by
  rw [Frame.present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff,List.append_eq_nil_iff]
  exact fun h => present (p:=0) (q:=4) (x:=front) (y:=rest++route a.x) (w:=a.ctrl.front)
    (by rw [List.length_append,length];rfl) (by decide) h.1.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
