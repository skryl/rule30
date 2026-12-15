import Rule30.TwoSixValveCursor

/-!
Carry the active width and log length forward arithmetically.
The width increases by one and the log grows by the label and
the new word. No verification scan is part of the controller.
-/
namespace Rule30.Two.Six.Valve.Cursor
open Ray.Field (Board)
open Ray (Table Label)
open Log (Holds Entry address labels)
open Relay (stage station Live)

variable {o b : Nat} {s : Board} {w xs tail : List Nat}

theorem complete (h : Holds s o (w++(b::xs)++tail)) (a : Allowed (b::xs))
    (l : 10≤address o (w++(b::xs)++tail).length) (r : Head s) (mode : Mode) (e : Bool) :
    let q := Relay.stage s o mode w.length xs.length
    finish q (w++(b::xs)++tail).length e=q.run e ∧
      Log.limit (q.run e) o=(w++(b::xs)++tail).length+(b::xs).length+1 := by
  have u : b<6 := a 0
  have v : data xs 0<6 := a 1
  let x := Relay.port s o mode 0 b (data xs 0)
  let t := x.finish e
  let d := Relay.value (gate mode 0 b (data xs 0)) e
  have f : Relay.Result s t o ((w++(b::xs)++tail)++[d]) :=
    Relay.both h l r mode (by decide) u v e
  have g : Holds t o ((w++[b])++xs++(tail++[d])) := by
    simpa only [List.append_assoc,List.singleton_append] using f.word
  have y : Allowed xs := fun j => a (j+1)
  have i : ((w++[b])++xs++(tail++[d])).length=(w++(b::xs)++tail).length+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  have k : 10≤address o ((w++[b])++xs++(tail++[d])).length := by
    rw [i];unfold address at l ⊢;omega
  have z := flow_eq g y u mode f.head k
  rw [i,show (w++[b]).length=w.length+1 by simp] at z
  constructor
  · simp only [finish,Relay.Stage.run,Relay.stage,(digits h).1,(digits h).2]
    exact z
  have q := (Relay.continued h a l r mode e).word.limit
  have len (ys : List Nat) : (Relay.modify e ys).length=ys.length := by cases ys <;> rfl
  rw [List.length_append,len,Six.length,←Nat.add_assoc] at q
  exact q

variable {m : Nat}

structure Layout (m : Nat) where
  count : Nat
  width : Nat
  command : Label m × Mode

def Layout.first (c : Layout m) := c.count+c.command.1.val+1

def Layout.issue (c : Layout m) (s : Board) :=
  let o := Ray.ROM.length m
  let t := label s o c.count (c.command.1.val+1)
  stage t o c.first c.command.2 (c.count-c.width) (c.width-1)

structure Fits (c : Layout m) (s : Board) (p : Table m) (z : Entry m) : Prop where
  active : Live s p z
  count : c.count=Log.limit s (Ray.ROM.length m)
  width : c.width=z.2.length
  move : c.command=select z.1 (data z.2 0) (p z.1)

variable {c : Layout m} {p : Table m} {z : Entry m}

theorem Fits.issue (h : Fits c s p z) : c.issue s=station s := by
  obtain ⟨w,_,a⟩ := h.active.ready.data.old
  let q := select z.1 (data z.2 0) (p z.1)
  let j := (w++Log.raw z).length
  have t : c.first=j+q.1.val+1 := by rw [Layout.first,h.count,h.move,a.limit]
  have u : c.count-c.width=(w++labels z.1).length := by
    rw [h.count,a.limit,h.width,Log.raw,List.length_append,List.length_append,
      List.length_append,←Nat.add_assoc,Nat.add_sub_cancel]
  have f := (a.sent (Log.label_legal q.1)).result
  have x : c.first=((w++Log.raw z)++labels q.1).length := by
    rw [t,List.length_append,labels,List.length_replicate,←Nat.add_assoc]
  rw [Layout.issue,(Relay.placement h.active a).1,u,x,h.count,h.move,a.limit,h.width,
    label_eq a]
  exact stage_eq f _ _ _

theorem Fits.progress (h : Fits c s p z) (e : Bool) :
    finish (station s) c.first e=Relay.step s e ∧
      Log.limit (Relay.step s e) (Ray.ROM.length m)=c.first+c.width+1 := by
  obtain ⟨w,_,a⟩ := h.active.ready.data.old
  let q := select z.1 (data z.2 0) (p z.1)
  let t := Log.send s (Ray.ROM.length m) (labels q.1)
  have f := a.sent (Log.label_legal q.1)
  obtain ⟨k,_,_,d⟩ := f.time
  have b : Head t := by unfold t;rw [d];exact h.active.head.after a.good _
  have x : Holds t (Ray.ROM.length m) ((w++labels z.1)++z.2++labels q.1) := by
    rw [List.append_assoc w]
    exact f.result
  have u := Relay.positive a h.active.ready.data.ok q.1
  have i : c.first=((w++labels z.1)++z.2++labels q.1).length := by
    rw [Layout.first,h.move,h.count,a.limit,Log.raw,←List.append_assoc w,
      List.length_append (as:=(w++labels z.1)++z.2),show (labels q.1).length=q.1.val+1 by simp [labels],
      ←Nat.add_assoc]
  have y : station s=Relay.stage t (Ray.ROM.length m) q.2 (w++labels z.1).length
      (z.2.length-1) := (Relay.placement h.active a).1
  obtain ⟨l,r⟩ := h.active.ready.data.ok
  rw [Relay.step,y,i,h.width]
  generalize z.2=xs at x u l r ⊢
  cases xs with
  | nil => simp at l
  | cons d xs => exact complete x r u b q.2 e

end Rule30.Two.Six.Valve.Cursor
