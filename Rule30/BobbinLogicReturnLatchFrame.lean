import Rule30.BobbinLogicReturnLatch

/-! The same controller supports either register order. The input
banks are independent of both counter values. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
open Action (rep)
open Drift (Sends)
open Stack (Banks)
open Sample (Frame)
set_option Elab.async false

def ordinary (a : Banks) : Frame := ⟨0,a.front,[0],a.center,[0],a.back⟩

theorem ordinary_eq (a : Banks) (x y : Nat) :
    (ordinary a).load x y=Stack.run a (Stack.count x) (Stack.count y) := rfl

def left (a : Banks) : Frame :=
  ⟨0,part false 1 3 zeros route a.front, unit,
   part true 3 4 route zeros a.center, other true,
   part true 4 0 zeros zeros a.back⟩

def right (a : Banks) : Frame :=
  ⟨0,part false 1 4 zeros zeros a.front, other false,
   part false 4 3 zeros route a.center, unit,
   part true 3 0 route zeros a.back⟩

theorem left_read (a : Banks) (x y : Nat) :
    Sends input ((left a).load (x+1) y).ones output ((ordinary a).load x y).ones := by
  have h : Sends input (left a).left (test false) a.front := deliver _ rfl
  have m : Sends (test true) (left a).middle (spare true) a.center := deliver _ rfl
  have b : Sends (spare true) (left a).right output a.back := deliver _ rfl
  exact (((h.join (read (Stack.count x))).join m).join (carry true (Stack.count y))).join b

theorem right_read (a : Banks) (x y : Nat) :
    Sends input ((right a).load x (y+1)).ones output ((ordinary a).load x y).ones := by
  have h : Sends input (right a).left (spare false) a.front := deliver _ rfl
  have m : Sends (spare false) (right a).middle (test false) a.center := deliver _ rfl
  have b : Sends (test true) (right a).right output a.back := deliver _ rfl
  exact (((h.join (carry false (Stack.count x))).join m).join (read (Stack.count y))).join b

theorem release {w v : Tape} (g : Sends input w output v) :
    turns ⟨0,w⟩ 47=⟨0,v⟩ := by
  have k := Scale.closes (p:=0) (q:=0) (i:=input) (a:=w) (by rw [g.1,aligned])
  rw [g.2] at k
  exact k

theorem left_positive (a : Banks) (x y : Nat) :
    turns ((left a).load (x+1) y) 47=(ordinary a).load x y :=
  release (left_read a x y)

theorem right_positive (a : Banks) (x y : Nat) :
    turns ((right a).load x (y+1)) 47=(ordinary a).load x y :=
  release (right_read a x y)

theorem other_idle (b : Bool) (n : Nat) : Idle (rep (other b) n) := by
  induction n with
  | zero => simp [Idle,rep]
  | succ n ih =>
    rw [rep]
    refine Idle.append ?_ ih
    cases b <;> simp [Idle,other]

theorem left_idle (a : Banks) (y : Nat) : Idle ((left a).load 0 y).ones := by
  simp only [Frame.load,left,Stack.count,show rep unit 0=[] by rfl,List.append_nil]
  exact (((parked _ _ _ _ _ _).append (parked _ _ _ _ _ _)).append
    (other_idle true _)).append (parked _ _ _ _ _ _)

theorem right_idle (a : Banks) (x : Nat) : Idle ((right a).load x 0).ones := by
  simp only [Frame.load,right,Stack.count,show rep unit 0=[] by rfl,List.append_nil]
  exact (((parked _ _ _ _ _ _).append (other_idle false _)).append
    (parked _ _ _ _ _ _)).append (parked _ _ _ _ _ _)

theorem present {p q : Digit} {x y w : Tape} (h : x.length=y.length) (k : p≠q) :
    part false p q x y w≠[] := by
  apply Stack.Cycle.changes (deliver w h)
  intro e
  have d := congrArg (fun z : Tape => z[6]?) e
  exact k (Option.some.inj d)

theorem left_present (a : Banks) : (left a).present=true := by
  rw [Frame.present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff,List.append_eq_nil_iff]
  exact fun h => present (p:=1) (q:=3) (x:=zeros) (y:=route) (w:=a.front)
    rfl (by decide) h.1.1

theorem right_present (a : Banks) : (right a).present=true := by
  rw [Frame.present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff,List.append_eq_nil_iff]
  exact fun h => present (p:=1) (q:=4) (x:=zeros) (y:=zeros) (w:=a.front)
    rfl (by decide) h.1.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
