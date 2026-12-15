import Rule30.DoubleRelayFixedSlot

/-!
The designated opening sites can realize every bit vector at the
same width and the represented input is unique. The other initial
cells are determined by the encoder and can change when the vector
is changed.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed

def mask (pre : Bits) (w : Nat) := data (pre++false::List.replicate w false) false
    (slot (width (pre.length+(w+1))) w)

def pins (x : Row) (m : Nat) : Nat → Bits
  | 0 => []
  | w+1 => x (slot m w)::pins x m w

def choose (pre : Bits) : Bits → Bits
  | [] => []
  | b::bs =>
    let c := b ^^ mask pre bs.length
    c::choose (pre++[c]) bs

theorem unmask (pre bs : Bits) (b q : Bool) :
    data (pre++b::bs) q (slot (width (pre++b::bs).length) bs.length)=
      (b ^^ mask pre bs.length) := by
  have u := readSlot pre bs (List.replicate bs.length false) b false q (by simp)
  let m := width (pre++b::bs).length
  let j := slot m bs.length
  have p : j<Wire.site m m := by unfold j m;rw [placeSlot];omega
  have a : data (pre++false::List.replicate bs.length false) q j=mask pre bs.length := by
    have e : width (pre++false::List.replicate bs.length false).length=m := by
      unfold m;simp
    have g : width (pre.length+(bs.length+1))=m := by unfold m;simp
    rw [mask,g,data,data,e,Wire.board,Wire.board,if_pos p,if_pos p]
  have f (u v t : Bool) (h : (u ^^ v)=(t ^^ false)) : u=(t ^^ v) := by
    cases u <;> cases v <;> cases t <;> first | rfl | contradiction
  exact (f _ _ _ u).trans (by rw [a])

theorem chosen (pre bs : Bits) : (choose pre bs).length=bs.length := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih => simp only [choose,List.length_cons,ih]

theorem pinsLength (x : Row) (m n : Nat) : (pins x m n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pins,List.length_cons,ih]

theorem assign (pre target : Bits) (q : Bool) :
    let bs := pre++choose pre target
    pins (data bs q) (width bs.length) target.length=target := by
  induction target generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    let c := b ^^ mask pre bs.length
    let ys := choose (pre++[c]) bs
    have l : ys.length=bs.length := chosen _ _
    change pins (data (pre++c::ys) q) (width (pre++c::ys).length) (b::bs).length=b::bs
    have a := unmask pre ys c q
    rw [l] at a
    have v : (c ^^ mask pre bs.length)=b := by unfold c;cases b <;> cases mask pre bs.length <;> rfl
    have h := ih (pre++[c])
    simp only [List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,pins,a,v];exact congrArg (List.cons b) h

theorem recover (pre bs : Bits) (q : Bool) :
    let w := pre++bs
    choose pre (pins (data w q) (width w.length) bs.length)=bs := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    have v (c : Bool) : ((b ^^ c) ^^ c)=b := by cases b <;> cases c <;> rfl
    have h := ih (pre++[b])
    simp only [List.append_assoc,List.singleton_append] at h
    dsimp only
    rw [List.length_cons,pins,unmask,choose,pinsLength,v]
    exact congrArg (List.cons b) h

theorem independent (target : Bits) (q : Bool) :
    let bs := choose [] target
    let m := width target.length
    let x := data bs q
    bs.length=target.length ∧ x (Wire.site m m)=q ∧ pins x m target.length=target ∧
      ∀ ys : Bits, ys.length=target.length → pins (data ys q) m target.length=target → ys=bs := by
  have g := chosen [] target
  have a := assign [] target q
  simp only [List.nil_append,g] at a
  have u := (supply (choose [] target) q).bit
  rw [length,g] at u
  refine ⟨g,u,a,?_⟩
  intro ys l h
  have r := recover [] ys q
  simp only [List.nil_append,l] at r
  rw [h] at r;exact r.symm

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
