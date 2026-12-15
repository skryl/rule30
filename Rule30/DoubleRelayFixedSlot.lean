import Rule30.DoubleRelayFixedLoop
import Rule30.DoubleRelayGuardMotor

/-!
The opening cells themselves have fixed input locations. At the
first differing bit the corresponding raw cell differs, and every
cell farther east agrees. The mask on each bit depends only on the
preceding upper bits. No later bit affects it.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At site)
open Routing.Op (Pins)

def lead : Bits → Nat → Tape
  | [],w => copies unit (cap w) [0,0,0]
  | b::pre,w => slice (cap (pre.length+(w+1))) b
      (copies back (cap (pre.length+(w+1))) (lead pre w))

def slot (m w : Nat) := address m w-↑(13*(m-width (w+1))+duration w)

theorem copyJoin (us : Tape) (n : Nat) (ds es : Tape) :
    copies us n (ds++es)=copies us n ds++es := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,copies,ih,List.append_assoc]

theorem tapeJoin (ds es : Tape) (x : Row) :
    OutPort.tape (ds++es) x=OutPort.tape ds (OutPort.tape es x) := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,OutPort.tape,OutPort.tape,ih]

theorem layout (pre rs : Bits) (b : Bool) :
    schedule (pre++b::rs)=lead pre rs.length++packet b rs := by
  induction pre with
  | nil => rw [List.nil_append,schedule,slice,lead,←copyJoin];rfl
  | cons c pre ih =>
    rw [List.cons_append,schedule,ih,List.length_append,List.length_cons,lead,slice,slice,
      copyJoin back,←List.append_assoc,copyJoin]

theorem more (pre rs : Bits) : width rs.length≤width (pre++rs).length := by
  induction pre with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.cons_append,List.length_cons,width];omega

theorem placeSlot (pre rs : Bits) (b : Bool) :
    let m := width (pre++b::rs).length
    slot m rs.length=site m m-22*↑(lead pre rs.length).length-18 := by
  have h := length (pre++b::rs)
  rw [layout,List.length_append,packet,List.length_cons,List.length_cons,restLength] at h
  have u := more pre (b::rs)
  rw [List.length_cons,width] at u
  dsimp only
  unfold slot address duration site Window.center
  rw [width]
  omega

theorem common (b c : Bool) (xs ys : Tape) (x y : Row) :
    Pins (OutPort.tape (digit b::xs) x) 17 (OutPort.tape (digit c::ys) y) := by
  have p (d : Bool) (ds : Tape) (z : Row) :
      Packet.Has (OutPort.tape (digit d::ds) z) (-22) 22 (OutPort.word (digit d)) :=
    (Routing.Op.ready (OutPort.safe (digit d)) (OutPort.shield (OutPort.tape ds z))).1
  have l : ∀ a b : Bool, ∀ j : Fin 22, 4<j.val →
      (OutPort.word (digit a)).testBit j.val=(OutPort.word (digit b)).testBit j.val := by
    decide +kernel
  intro i lo hi
  let j : Fin 22 := ⟨(i+22).toNat,by omega⟩
  have e := ((p b xs x j.val j.isLt).symm.trans
    (l b c j (by dsimp [j];omega))).trans (p c ys y j.val j.isLt)
  rwa [show -22+↑j.val=i by dsimp [j];omega] at e

theorem right (pre xs ys : Bits) (b c q : Bool) (e : xs.length=ys.length) :
    let m := width (pre++b::xs).length
    ∀ j>slot m xs.length,data (pre++b::xs) q j=data (pre++c::ys) q j := by
  have u : width (pre++c::ys).length=width (pre++b::xs).length := by
    simp only [List.length_append,List.length_cons,e]
  dsimp only
  rw [placeSlot pre xs b]
  intro j h
  rw [data,data,u,Wire.board,Wire.board]
  split
  · rename_i f
    rw [layout,layout,←e,tapeJoin,tapeJoin]
    exact OutPort.tapePins _ (common b c _ _ _ _) _ (by omega) (by omega)
  rfl

theorem readSlot (pre xs ys : Bits) (b c q : Bool) (e : xs.length=ys.length) :
    let j := slot (width (pre++b::xs).length) xs.length
    (data (pre++b::xs) q j ^^ data (pre++c::ys) q j)=(b ^^ c) := by
  have s := Routing.Op.edge (data (pre++b::xs) q) (data (pre++c::ys) q)
    (wait pre (b::xs)+duration xs.length) (address (width (pre++b::xs).length) xs.length)
    (right pre xs ys b c q e)
  have z := (intervention pre ys c q).1
  have u : width (pre++c::ys).length=width (pre++b::xs).length := by
    simp only [List.length_append,List.length_cons,e]
  have v : wait pre (c::ys)=wait pre (b::xs) := by
    simp only [wait,List.length_append,List.length_cons,e]
  rw [u,v,←e] at z
  rw [(intervention pre xs b q).1,z] at s
  exact s.symm

theorem separation (pre xs ys : Bits) (b q : Bool) (e : xs.length=ys.length) :
    Rightmost (data (pre++b::xs) q) (data (pre++(!b)::ys) q)
      (slot (width (pre++b::xs).length) xs.length) := by
  refine ⟨?_,right _ _ _ _ _ _ e⟩
  intro h
  have r := readSlot pre xs ys b (!b) q e
  simp only [h,Bool.xor_self,Bool.xor_not_self] at r
  contradiction

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
