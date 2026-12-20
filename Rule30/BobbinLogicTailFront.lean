import Rule30.BobbinLogicTailCompress

/-! The growing unit and a returning terminal share all their entering
phases. At every cut their emitted words have incomparable prefixes.
The controller may contribute up to three copies of 2 to the deposit.
Only agreement after one sweep is required at return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Front
open Action (below rep)
open Drift (Sends)
open Ages.Fold (Same image)
set_option Elab.async false

def Starts (v w : Tape) := ∃z,w=v++z

variable {v w x y t s h : Tape} {a k : Nat}

theorem Starts.trans (b : Starts x y) (c : Starts y t) : Starts x t := by
  obtain ⟨u,rfl⟩ := b
  obtain ⟨z,rfl⟩ := c
  exact ⟨u++z,(List.append_assoc _ _ _)⟩

theorem Starts.cancel (b : Starts (w++x) (w++y)) : Starts x y := by
  obtain ⟨u,b⟩ := b
  rw [List.append_assoc] at b
  exact ⟨u,List.append_cancel_left b⟩

theorem Starts.size (b : Starts x y) : x.length≤y.length := by
  obtain ⟨u,rfl⟩ := b
  simp

theorem Starts.left (b : Starts x y) (s : Tape) : Starts (below x s) (below y s) := by
  obtain ⟨u,rfl⟩ := b
  rw [Action.below.product]
  exact ⟨_,rfl⟩

theorem Starts.emit (b : Starts x y) : Starts (image x) (image y) := by
  exact b.left [0]

theorem Starts.move (b : Starts x y) (p : Digit) : Starts (Normal.move p x) (Normal.move p y) := by
  obtain ⟨u,rfl⟩ := b
  rw [Normal.move,Normal.move,List.map_append]
  exact ⟨_,rfl⟩

theorem carries (b : Starts (image x) (image y)) (s : Tape) :
    Starts (image (below x s)) (image (below y s)) := by
  cases s with
  | nil => exact b
  | cons p s =>
    rw [below,below,Ages.Fold.translate p x,Ages.Fold.translate p y]
    exact ((b.move p).left s).emit

theorem within (v : Tape) (l : a≤k) : Starts (rep v a) (rep v k) := by
  refine ⟨rep v (k-a),?_⟩
  rw [←rep.add,Nat.add_sub_of_le l]

theorem emitted (n : Nat) (z : Tape) :
    image (rep [2] n++z)=rep [1] n++image z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,rep,List.append_assoc]
    change (send 0 ([2]++_)).ones=_
    rw [send.append]
    exact congrArg (List.cons (1:Digit)) ih

theorem single (n : Nat) : image (rep [2] n)=rep [1] n := by
  simpa [show image []=[] from rfl] using emitted n []

theorem raised (g : Sends h [2] h (rep [2] 5)) (n : Nat) :
    image (below (rep [2] n) h)=rep [1] (5*n) := by
  rw [(Scale.copies g n).2,←rep.mul,single]

theorem grow (g : Sends h [2] h (rep [2] 5)) (f : Same (below t h) (rep [2] a++t))
    (d : a≤3) (l : 0<k) (b : Starts (rep [1] k) (image t)) :
    Starts (rep [1] (k+1)) (image t) := by
  rw [←single] at b
  have c := carries b h
  rw [raised g,f.value,emitted] at c
  have z := (within [1] (a:=a+(k+1)) (by omega : a+(k+1)≤5*k)).trans c
  rw [rep.add] at z
  exact z.cancel

theorem apart (g : Sends h [2] h (rep [2] 5)) (f : Same (below t h) (rep [2] a++t))
    (d : a≤3) : ¬Starts [1] (image t) := by
  intro e
  have b (n : Nat) : Starts (rep [1] (n+1)) (image t) := by
    induction n with
    | zero => exact e
    | succ n ih => exact grow g f d (by omega) ih
  have r := (b (image t).length).size
  rw [Pulse.volume] at r
  simp at r
  omega

theorem notShort (g : Sends h [2] h (rep [2] 5)) (f : Same (below t h) (rep [2] a++t))
    (d : a≤3) (n : image t≠[]) (k : Nat) : ¬Starts (image t) (rep [1] k) := by
  rintro ⟨z,e⟩
  have p := List.length_pos_iff.mpr n
  cases k with
  | zero =>
    have j := congrArg List.length e
    rw [rep,List.length_nil,List.length_append] at j
    omega
  | succ k =>
    apply apart g f d
    generalize image t = w at n e ⊢
    cases w with
    | nil => contradiction
    | cons i w =>
      rw [rep,List.cons_append] at e
      have l := (List.cons.inj e).1
      subst i
      exact ⟨w,rfl⟩

theorem disjoint (g : Sends (s++h) [2] (s++h) (rep [2] 5))
    (f : Same (below t (s++h)) (rep [2] a++t)) (d : a≤3) (n : image t≠[]) :
    ¬Starts (image (below [2] s)) (image (below t s)) ∧
    ¬Starts (image (below t s)) (image (below [2] s)) := by
  constructor
  · intro b
    have z := carries b h
    rw [←Action.below.append,←Action.below.append,g.2,f.value,emitted,single] at z
    have v := (within [1] (a:=a+1) (by omega : a+1≤5)).trans z
    rw [rep.add] at v
    exact apart g f d v.cancel
  · intro b
    have z := carries b h
    rw [←Action.below.append,←Action.below.append,g.2,f.value,emitted,single,
      show rep [1] 5=rep [1] a++rep [1] (5-a) by rw [←rep.add,Nat.add_sub_of_le (by omega)]] at z
    exact notShort g f d n _ z.cancel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Front
