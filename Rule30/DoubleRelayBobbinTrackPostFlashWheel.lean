import Rule30.CompassQueueFlarePortReady
import Rule30.CompassQueueFlareCut

/-! A four-stage westbound relay. Only four guard sites separate the
periodic background from the active bit. The region east of it may be
different at every handoff. No input-dependent western strip is needed
on the autonomous orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
set_option Elab.async false
set_option maxHeartbeats 2000000

inductive Slot where | a | b | c | d
  deriving DecidableEq, Repr

def Slot.next : Slot → Slot
  | .a => .b
  | .b => .c
  | .c => .d
  | .d => .a

def Slot.ticks : Slot → Nat
  | .a => 1
  | .b => 4
  | .c => 3
  | .d => 18

def Slot.west : Slot → Int
  | .a => 1
  | .b => 2
  | .c => 1
  | .d => 9

def Slot.payload (k : Slot) (q : Bool) := if k=.c then q else !q

private def start : Slot → Nat
  | .a => 17
  | .b => 18
  | .c => 22
  | .d => 25

def low : Slot → Nat
  | .a => 12
  | .b => 15
  | .c => 7
  | .d => 15

def Slot.guard (k : Slot) := low k / 2

def angle : Slot → Int
  | .a => 130
  | .b => 25
  | .c => 36
  | .d => 9

def Slot.phase (k : Slot) := angle k+1

/-- Position j is the raw bit at the eastern edge of the guard. -/
def Socket (x : Row) (j : Int) (k : Slot) (q : Bool) :=
  Base x (j-5) (angle k) ∧ word x (j-5) 6=low k+32*q.toNat

private def shift (k : Slot) (u : Nat) : Int :=
  ↑((start k+u)/2)-↑(start k/2)

private def ray (k : Slot) (u : Nat) := decide ((start k+u)%2=1)

private def stock (k : Slot) (u : Nat) : Int :=
  angle k+39*↑u-shift k u

private def mask (k : Slot) (q : Bool) (j : Nat) : List Nat :=
  (match k,q with
    | .a,false => [[12, 76, 140, 204],
      [47, 175, 239]]
    | .a,true => [[44, 108, 172, 236],
      [79, 207]]
    | .b,false => [[15, 79, 143, 207],
      [17, 113, 145, 209, 241],
      [52, 116, 180, 244],
      [22, 86, 150, 214],
      [103, 167, 231]]
    | .b,true => [[47, 111, 175, 239],
      [33, 97, 161, 225],
      [100, 228],
      [62, 190],
      [7, 135]]
    | .c,false => [[7, 71, 135, 199],
      [8, 104, 136, 200, 232],
      [57, 89, 185, 249],
      [15, 79, 143, 207]]
    | .c,true => [[39, 103, 167, 231],
      [56, 120, 184, 248],
      [25, 153],
      [47, 175, 239]]
    | .d,false => [[15, 79, 143, 207],
      [32, 160, 224],
      [48, 112, 176, 240],
      [49, 177],
      [90, 154, 218],
      [150, 214],
      [82, 242],
      [60, 188],
      [71, 135, 199],
      [145, 209],
      [90, 250],
      [22, 150],
      [50, 178, 242],
      [62, 190],
      [66, 130, 194],
      [141, 205],
      [117, 213],
      [40, 168],
      [108, 172, 236]]
    | .d,true => [[47, 111, 175, 239],
      [64, 192],
      [96, 224],
      [97],
      [50, 178],
      [62, 190],
      [66, 130, 194],
      [140, 204],
      [119, 215],
      [33, 161],
      [114, 178, 242],
      [62],
      [66, 194],
      [206],
      [114],
      [61],
      [69, 197],
      [216],
      [76]]
  ).getD j []

private def valid (k : Slot) (q : Bool) (u : Nat) : Bool :=
  (mask k q u).all fun w => [w,w+256].all fun v =>
    decide (ray k u=true ∨ bit (stock k u-1)=true ∨ v.testBit 0=bit (stock k u)) &&
    decide (pass 8 (stock k u) (ray k u) v ∈ mask k q (u+1))

private theorem safe (k : Slot) (q : Bool) :
    ∀u : Fin k.ticks,valid k q u.val=true := by
  cases k <;> cases q <;> decide +kernel

private theorem beginMask (k : Slot) (q : Bool) : ∀v : Fin 4,
    low k+32*q.toNat+64*v.val ∈ mask k q 0 := by
  cases k <;> cases q <;> decide +kernel

private theorem endMask (k : Slot) (q : Bool) :
    (mask k q k.ticks).all (fun w => decide (w%64=low k.next+32*(k.payload q).toNat))=true := by
  cases k <;> cases q <;> decide +kernel

variable {x : Row} {j : Int} {k : Slot} {q : Bool}

private def Keeps (x : Row) (j p : Int) (l : List Nat) :=
  Base x j p ∧ word x j 8 ∈ l

private theorem advance {u : Nat} (l : u<k.ticks)
    (h : Keeps x j (stock k u) (mask k q u)) :
    Keeps (Rule30.step x) (j-back (ray k u)) (stock k u+39-back (ray k u)) (mask k q (u+1)) := by
  have s : word x j 9 ∈ [word x j 8,word x j 8+256] := by
    have a : word x j 9%256=word x j 8 := Center.Reverse.crop ..
    have r : word x j 9<512 := short ..
    simp
    omega
  have z := safe k q ⟨u,l⟩
  rw [valid,List.all_eq_true] at z
  have r := List.all_eq_true.mp (z _ h.2) _ s
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at r
  constructor
  · apply h.1.next
    rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at r
    exact r.1
  have c : x (j-1)=bit (stock k u-1) := by rw [h.1 _ (by omega),show stock k u+(j-1-j)=stock k u-1 by omega]
  have f : x (j-2)=bit (stock k u-2) := by rw [h.1 _ (by omega),show stock k u+(j-2-j)=stock k u-2 by omega]
  have g : pass 8 (stock k u) (ray k u) (word x j 9) ∈ mask k q (u+1) := r.2
  cases d : ray k u
  · have m := Center.Masks.word_next x (j-1) 8
    rw [Int.sub_add_cancel,c] at m
    rw [back,if_neg (by decide),Int.sub_zero,m]
    rw [d] at g
    exact g
  have m := Center.Masks.word_next x (j-2) 8
  rw [show j-2+1=j-1 by omega,
    show word x (j-1) (8+1)=(x (j-1)).toNat+2*word x (j-1+1) 8 from rfl,
    f,c,Int.sub_add_cancel] at m
  rw [back,if_pos rfl,m]
  rw [d,pass,if_pos rfl,show 9=8+1 from rfl,Center.Reverse.crop] at g
  exact g

private theorem resume {u : Nat}
    (h : Keeps x (j-5-shift k u) (stock k u) (mask k q u))
    (v : Nat) (l : u+v≤k.ticks) :
    Keeps (run x v) (j-5-shift k (u+v)) (stock k (u+v)) (mask k q (u+v)) := by
  induction v with
  | zero => exact h
  | succ v ih =>
    have z := advance (k:=k) (u:=u+v) (q:=q) (by omega) (ih (by omega))
    have g : shift k (u+v+1)=shift k (u+v)+back (ray k (u+v)) := by
      unfold shift back ray
      split <;> rename_i p <;> simp only [decide_eq_true_eq] at p <;> omega
    have p : stock k (u+v+1)=stock k (u+v)+39-back (ray k (u+v)) := by
      unfold stock; omega
    rw [run,←Nat.add_assoc,p,show j-5-shift k (u+v+1)=j-5-shift k (u+v)-back (ray k (u+v)) by omega]
    exact z

private theorem finish
    (r : Keeps x (j-5-shift k k.ticks) (stock k k.ticks) (mask k q k.ticks)) :
    Socket x (j-k.west) k.next (k.payload q) := by
  have g : j-5-shift k k.ticks=j-k.west-5 := by
    have s : shift k k.ticks=k.west := by cases k <;> decide
    omega
  rw [g] at r
  refine ⟨r.1.phase (by cases k <;> decide),?_⟩
  rw [←Port.shrink _ _ 8 6 (by decide)]
  exact of_decide_eq_true (List.all_eq_true.mp (endMask k q) _ r.2)

theorem Socket.advance (h : Socket x j k q) :
    Socket (run x k.ticks) (j-k.west) k.next (k.payload q) := by
  have u : Keeps x (j-5-shift k 0) (stock k 0) (mask k q 0) := by
    have e : shift k 0=0 := by unfold shift;omega
    have p : stock k 0=angle k := by unfold stock;rw [e];omega
    rw [p,e,Int.sub_zero]
    refine ⟨h.1,?_⟩
    have s : word x (j-5) 8%64=low k+32*q.toNat :=
      (Port.shrink _ _ 8 6 (by decide)).trans h.2
    have v : word x (j-5) 8<256 := short ..
    have g := beginMask k q ⟨word x (j-5) 8/64,by omega⟩
    dsimp only at g
    rwa [show low k+32*q.toNat+64*(word x (j-5) 8/64)=word x (j-5) 8 by omega] at g
  have r := resume (u:=0) (j:=j) (k:=k) (q:=q) u k.ticks (by omega)
  rw [Nat.zero_add] at r
  exact finish r

/-- The existing ten-cell Cut profile lies one tick into the
fourth stage. It needs no adapter to supply the first socket. -/
theorem enter (h : Cut.PulseAt x j q) : Socket (run x 17) (j-3) .a q := by
  have u : Keeps x (j+6-5-shift .d 1) (stock .d 1) (mask .d (!q) 1) := by
    rw [show j+6-5-shift .d 1=j by rw [show shift .d 1=1 by decide];omega,
        show stock .d 1=47 by decide]
    refine ⟨h.1,?_⟩
    rw [←Port.shrink _ _ 10 8 (by decide),h.2]
    cases q <;> decide +kernel
  have z := finish (k:=.d) (j:=j+6) (q:=!q)
    (resume (u:=1) (j:=j+6) (k:=.d) (q:=!q) u 17 (by decide))
  rwa [show j+6-Slot.d.west=j-3 by rw [show Slot.d.west=9 by decide];omega,
    show Slot.d.payload (!q)=q by cases q <;> rfl] at z

theorem Socket.bit (h : Socket x j k q) : x j=q := by
  have z := Center.word_bit x (j-5) (show 5<6 by decide)
  rw [h.2,show j-5+↑(5:Nat)=j by omega] at z
  rw [←z]
  cases k <;> cases q <;> decide

/-- The three live contacts immediately before stage A carry q,!q,q.
The theorem covers arbitrary material east of the incoming D bit. -/
theorem Socket.triple (h : Socket x j .d q) :
    Base (run x 17) (j-14) 91 ∧
      word (run x 17) (j-14) 7=if q then 88 else 40 := by
  have u : Keeps x (j-5-shift .d 0) (stock .d 0) (mask .d q 0) := by
    rw [show shift .d 0=0 by decide,Int.sub_zero,show stock .d 0=angle .d by decide]
    refine ⟨h.1,?_⟩
    have s : word x (j-5) 8%64=low .d+32*q.toNat :=
      (Port.shrink _ _ 8 6 (by decide)).trans h.2
    have v : word x (j-5) 8<256 := short ..
    have g := beginMask .d q ⟨word x (j-5) 8/64,by omega⟩
    dsimp only at g
    rwa [show low .d+32*q.toNat+64*(word x (j-5) 8/64)=word x (j-5) 8 by omega] at g
  have r := resume (u:=0) (j:=j) (k:=.d) (q:=q) u 17 (by decide)
  rw [Nat.zero_add,show shift .d 17=9 by decide,show j-5-9=j-14 by omega] at r
  refine ⟨r.1.phase (by decide),?_⟩
  rw [←Port.shrink _ _ 8 7 (by decide)]
  have e : (mask .d q 17).all (fun w => decide (w%128=if q then 88 else 40))=true :=
    by cases q <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e _ r.2)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
