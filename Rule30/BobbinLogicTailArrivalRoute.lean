import Rule30.BobbinLogicTailArrivalGrid

/-! A certificate is a list of checks, including ordinary partial
sweeps that exchange the registers. The checker requires a strict
decrease somewhere in the list and restores the logical order. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
open Sample (Frame)
open Action (rep)
set_option Elab.async false

def front (a : Frame) : Frame :=
  let u := send a.write a.left
  ⟨u.write,[],a.first,a.middle,a.second,a.right++u.ones⟩

theorem frontCut (a : Frame) (x y : Nat) : Cut (a.load x y) ((front a).load x y) := by
  let b := rep a.first (Stack.count x)++a.middle++rep a.second (Stack.count y)++a.right
  have t : Cut ⟨a.write,a.left++b⟩
      ⟨(send a.write a.left).write,b++(send a.write a.left).ones⟩ := Cut.portion rfl
  simpa only [Frame.load,front,b,List.append_assoc,List.nil_append] using t

def exchange (a : Frame) : Frame :=
  let u := send a.write a.left
  let v := send u.write a.middle
  ⟨v.write,[],a.second,a.right++u.ones,Branch.sec a.first u.write,v.ones⟩

theorem exchangeCut {a : Frame} (g : Branch.jump a.first=0) (x y : Nat) :
    Cut (a.load x y) ((exchange a).load y x) := by
  let u := send a.write a.left
  let v := send u.write a.middle
  let b := rep a.second (Stack.count y)++a.right
  have h := Radix.transparent.mpr g
  have s : send a.write (a.left++rep a.first (Stack.count x)++a.middle)=
      ⟨v.write,u.ones++(rep (Branch.sec a.first u.write) (Stack.count x)++v.ones)⟩ := by
    rw [List.append_assoc,send.append,send.append,h.rep]
    have e := Branch.sec.rep h (Stack.count x) u.write
    unfold Branch.sec at e
    change pre u.ones (pre (send u.write (rep a.first (Stack.count x))).ones v)=_
    rw [e];rfl
  have t := Cut.portion (y:=b) s
  simpa only [Frame.load,exchange,u,v,b,List.append_assoc,List.nil_append] using t

theorem forward {a b : State} {i : Nat} (e : turns a i=b) : Ahead a b 0 where
  complete h := (Depth.drop a i).mpr (e.symm ▸ h)
  sound k h := by
    have u := h.more (show k≤i+k by omega)
    rw [Empty,turns.add,e] at u
    exact ⟨Nat.zero_le _,u⟩

inductive Move where
  | meet (next : Frame) (i j : Nat)
  | sweep (next : Frame) (i : Nat)
  | front
  | exchange

def accepts (b : Frame) : List Move → Frame → Bool → Bool → Bool
  | [],a,flipped,strict => (!flipped && strict) && Sample.quick a b 0
  | .meet c i j::t,a,f,_ => check a c i j && accepts b t c f true
  | .sweep c i::t,a,f,s => Sample.quick a c i && accepts b t c f s
  | .front::t,a,f,s => accepts b t (front a) f s
  | .exchange::t,a,f,s =>
    decide (Branch.jump a.first=0) && accepts b t (exchange a) (!f) s

def orient (a : Frame) (f : Bool) (x y : Nat) :=
  if f then a.load y x else a.load x y

theorem route {a b : Frame} {l : List Move} {f s : Bool} (h : accepts b l a f s=true)
    (x y : Nat) : Ahead (orient a f x y) (b.load x y) (if s then 0 else 1) := by
  induction l generalizing a f s with
  | nil =>
    simp only [accepts,Bool.and_eq_true,Bool.not_eq_true,Sample.fast] at h
    have z : f=false := by have u := h.1.1;cases f <;> first | rfl | contradiction
    rw [orient,z,h.1.2]
    exact forward (h.2 x y)
  | cons m t ih =>
    cases m with
    | meet c i j =>
      rw [accepts,Bool.and_eq_true] at h
      have v : Ahead (orient a f x y) (orient c f x y) 1 := by
        cases f
        · exact verified h.1 x y
        exact verified h.1 y x
      exact (v.thenStep (ih h.2)).weaken (by cases s <;> decide)
    | sweep c i =>
      rw [accepts,Bool.and_eq_true,Sample.fast] at h
      have v : Ahead (orient a f x y) (orient c f x y) 0 := by
        cases f
        · exact forward (h.1 x y)
        exact forward (h.1 y x)
      simpa only [Nat.zero_add] using v.thenStep (ih h.2)
    | front =>
      rw [accepts] at h
      have v : Cut (orient a f x y) (orient (front a) f x y) := by
        cases f
        · exact frontCut a x y
        exact frontCut a y x
      simpa only [Nat.zero_add] using v.step.thenStep (ih h)
    | exchange =>
      rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
      have v : Cut (orient a f x y) (orient (exchange a) (!f) x y) := by
        cases f
        · exact exchangeCut h.1 x y
        exact exchangeCut h.1 y x
      simpa only [Nat.zero_add] using v.step.thenStep (ih h.2)

def ok (a b : Frame) (l : List Move) := accepts b l a false false

theorem certifies {a b : Frame} {l : List Move} (h : ok a b l=true) (x y : Nat) :
    Ahead (a.load x y) (b.load x y) 1 := route h x y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
