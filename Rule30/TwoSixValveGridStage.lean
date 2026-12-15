import Rule30.TwoSixValveGrid

/-!
A fixed-size block followed by the arithmetic contact. Both
successors finish every remaining digit on the supplied row.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray.Field (Board)
open Ray (Table)
open Log (Holds Entry address labels raw)
open Relay (Stage)
open Cursor (Layout Fits)

structure Phase (s : Board) (o : Nat) (mode : Mode)
    (v xs : List Nat) (q : Stage) : Prop where
  before : ∃ n, 0<n ∧ q.out.row=s.after n
  start : q.out.start=address o v.length
  carries : Echo.Carries q.out (data (sweep mode 0 xs) 0) (s.read 0)
  after : ∀ e, Relay.Passed s (q.run e) (q.out.input e) o
    (v++Relay.modify e (sweep mode 0 xs))
  result : ∀ e, Cursor.finish q v.length e=q.run e ∧
    Log.limit (q.run e) o=v.length+xs.length+1
  normal : q.run false=Log.send s o (sweep mode 0 xs)

theorem phase {o : Nat} {s : Board} {w xs tail : List Nat}
    (h : Holds s o (w++xs++tail)) (a : Allowed xs) (n : 0<xs.length)
    (l : 10≤address o (w++xs++tail).length) (r : Head s) (mode : Mode) :
    Phase s o mode (w++xs++tail) xs
      (Relay.stage s o mode w.length (xs.length-1)) := by
  cases xs with
  | nil => simp at n
  | cons b xs =>
    simp only [List.length_cons,Nat.add_sub_cancel]
    refine ⟨Relay.arrival h a l r mode,?_,Echo.at_stage h a l r mode,
      Relay.continued h a l r mode,Cursor.complete h a l r mode,?_⟩
    · simp only [Relay.stage,Relay.port,ALU.Latch.start,ALU.hold,h.limit]
    rw [Relay.usual_flow h a l r mode,ALU.flow_eq h a (by decide) mode r l,Log.flow_correct h a (by decide)]

variable {m : Nat} {c : Layout m} {p : Table m} {s : Board} {z : Entry m}

def first (c : Layout m) := c.count+(m+3)

def issue (c : Layout m) (p : Table m) (s : Board) :=
  let o := Ray.ROM.length m
  let t := send s o c.count (block p c.command.1)
  Cursor.stage t o (first c) c.command.2 (c.count-c.width) (c.width-1)

structure Path (c : Layout m) (p : Table m) (s : Board) (z : Entry m) : Prop where
  before : ∃ n, 0<n ∧ (issue c p s).out.row=s.after n
  index : (issue c p s).out.start=address (Ray.ROM.length m) (first c)
  carries : Echo.Carries (issue c p s).out (data (Finite.step p z).2 0) (s.read 0)
  after : ∀ e, ∃ j, 0<j ∧ (issue c p s).run e=((issue c p s).out.input e).after j
  live : ∀ e, Relay.Live ((issue c p s).run e) p (Relay.next p z e)
  result : ∀ e, Cursor.finish (issue c p s) (first c) e=(issue c p s).run e ∧
    Log.limit ((issue c p s).run e) (Ray.ROM.length m)=first c+c.width+1
  signal : ∀ e, ((issue c p s).run e).read (alarm (Ray.ROM.length m) c.count)=bit p c.command.1
  normal : (issue c p s).run false=Log.send s (Ray.ROM.length m)
    (block p c.command.1++(Finite.step p z).2)

theorem path (h : Fits c s p z) : Path c p s z := by
  obtain ⟨w,g,a⟩ := h.active.ready.data.old
  let old := w++raw z
  let v := old++block p c.command.1
  let o := Ray.ROM.length m
  let t := Log.send s o (block p c.command.1)
  have f := a.sent (legal p c.command.1)
  obtain ⟨k,_,_,atK⟩ := f.time
  have b : Head t := by unfold t;rw [atK];exact h.active.head.after a.good _
  have u : Holds t o ((w++labels z.1)++z.2++block p c.command.1) := by
    rw [List.append_assoc w];exact f.result
  have y : 10≤address o ((w++labels z.1)++z.2++block p c.command.1).length := by
    have j : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
    have i := Nat.mul_le_mul_right (m+1) j
    have l := h.active.ready.data.ok.1
    simp only [address,List.length_append,labels,List.length_replicate,size,o,Ray.ROM.length]
    omega
  have x : c.count=old.length := h.count.trans a.limit
  have l : first c=v.length := by simp only [first,x,v,List.length_append,size]
  have i : c.count-c.width=(w++labels z.1).length := by
    rw [x,h.width,show old=w++raw z from rfl,raw,←List.append_assoc,List.length_append,
      Nat.add_sub_cancel]
  have j : issue c p s=Relay.stage t o c.command.2 (w++labels z.1).length (z.2.length-1) := by
    rw [issue,i,x,h.width,l,send_eq a (legal p c.command.1)]
    exact Cursor.stage_eq f.result _ _ _
  have d : Phase t o c.command.2 v z.2 (issue c p s) := by
    rw [j]
    unfold v old raw
    rw [←List.append_assoc w]
    exact phase u h.active.ready.data.ok.2 h.active.ready.data.ok.1 y b _
  have q : c.command.1=(Finite.step p z).1 := by rw [h.move];rfl
  have n : sweep c.command.2 0 z.2=(Finite.step p z).2 := by rw [h.move];rfl
  have r := h.active.ready.rom
  have pos : 0<Ray.ROM.length m := by unfold Ray.ROM.length;omega
  have hist (e : Bool) : Holds ((issue c p s).run e) o
      ((old++raw (guard p c.command.1))++raw (Relay.next p z e)) := by
    have h := (d.after e).word
    rw [n] at h
    simp only [Relay.next,Relay.adjust,raw,List.append_assoc,q,v,block] at h ⊢
    exact h
  constructor
  · obtain ⟨m,a,e⟩ := d.before
    exact ⟨k+m,by omega,by rw [e];unfold t;rw [atK,Log.after_add]⟩
  · rw [l];exact d.start
  · have h := d.carries
    have t0 : t.read 0=s.read 0 := f.keep _ (by unfold address;omega)
    rw [n,t0] at h
    exact h
  · exact fun e => (d.after e).later
  · intro e
    refine ⟨⟨?_,Relay.valid (h.active.ready.data.ok.step p) e,
      old++raw (guard p c.command.1),(g.more h.active.ready.data.ok).more (valid ..),hist e⟩,
      (d.after e).head⟩
    intro i b
    exact ((d.after e).keep i b).trans ((f.keep _ (by unfold address;omega)).trans (r _ b))
  · intro e
    rw [l,h.width]
    exact d.result e
  · intro e
    rw [x]
    exact flag (hist e)
  rw [Log.send_append,d.normal,n]

end Rule30.Two.Six.Valve.Grid
