import Rule30.LampStopMaskPins
/-!
Expose X0 and X1 by raw eight-site reads and deletion of all-zero
slots. Each data command is used only once by the register. It
exposes its tail marks during the initial idle pairs, before the
leading mark reaches the register. The chosen high lane is static
for each letter of the shared substitution word.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 2400000

def window (x : Row) (j : Int) (k : Nat) (v : Bool) :=
  let a := x (j+↑k)
  let z := x j
  TrackSpool.Window.trim ((if v then [z,a] else [a,z]) ++
    [x (j+5),x (j+6),x (j+40),x (j+45),x (j+46),x (j+94)])
def lead (x : Row) (m : Nat) (v : Bool) := window (run x 137) (origin m-189) 134 v
def single (x : Row) (m : Nat) := window (run x 137) (origin m-169) 120 false
def beacon (x : Row) (z : Int) (k : Nat) : Word → Word
  | [] => []
  | v::u => window (run x (432*(k+1))) (z+↑(432*(k+1):Nat)) 74 v ++ beacon x z (k+1) u

variable {x : Row} {n a i k : Nat} {j : Int} {b p : Bool} {u v : Commands} {s : Fin 3}

theorem project (h : Has x j n a) (g : pins a i k b=true)
    (e : i+k<n) (l : i+94<n) (letter : Bool) :
    window x (j+↑i) k letter=if b then Weave.letter letter else [] := by
  simp only [pins,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.or_eq_false_iff] at g
  obtain ⟨c,⟨⟨⟨⟨⟨⟨f,r⟩,w⟩,z⟩,d⟩,m⟩,t⟩⟩ := g
  have q (a' : Nat) (ha : i+a'<n) :
      x (j+↑i+↑a')=a.testBit (i+a') := by rw [h _ ha];simp [Int.add_assoc]
  erw [window,q k e,c,←h i (by omega),q 5 (by omega),q 6 (by omega),
    q 40 (by omega),q 45 (by omega),q 46 (by omega),q 94 l,f,r,w,z,d,m,t]
  cases letter <;> cases b <;> rfl

theorem observe (h : Live x (stateBit p) (data b::0::u)) (letter : Bool) :
    let m := u.length+2
    run x 137 (origin m-55)=b ∧
    lead x m letter=(if b then Weave.letter letter else []) ∧
    single x m=(if b then [] else Weave.letter false) := by
  have d := mark (present h)
  obtain ⟨g,e⟩ := writes b p
  have f := project d g (by decide) (by decide) letter
  have r := project d e (by decide) (by decide) false
  have m := d (326+134) (by decide)
  rw [beq_iff_eq.mp ((Bool.and_eq_true _ _).mp g).1,
    show origin (u.length+2)-652+137+↑(326+134:Nat)=origin (u.length+2)-55 by omega] at m
  rw [show origin (u.length+2)-652+137+↑(326:Nat)=origin (u.length+2)-189 by omega] at f
  rw [show origin (u.length+2)-652+137+↑(346:Nat)=origin (u.length+2)-169 by omega] at r
  exact ⟨m.symm,f,by cases b <;> exact r⟩

def position (m d i : Nat) := origin m-326*(↑(2*d+i:Nat)+1)

theorem waitingAt (d : Nat) (h : Live x s (Sail.idle d++(u++data b::v))) (e : k≤d) :
    Has (run x (432*k))
      (position (2*d+(u++data b::v).length) d u.length + ↑(432*k:Nat)) 326
      (trit.command (data b)) := by
  have eq : Sail.idle d=Sail.idle k++Sail.idle (d-k) := by
    rw [Sail.idle,Sail.idle,Sail.idle,List.replicate_append_replicate,
      show 2*k+2*(d-k)=2*d by omega]
  rw [eq,List.append_assoc] at h
  have q := h.skip
  rw [←List.append_assoc] at q
  have r := packet q
  simp only [Sail.idle,List.length_replicate,List.length_append,List.length_cons] at r
  rw [show 216*(2*k)=432*k by omega] at r
  rw [show position (2*d+(u++data b::v).length) d u.length+↑(432*k:Nat)=
      origin (2*(d-k)+u.length+(v.length+1))-326*(↑(2*(d-k)+u.length:Nat)+1) by
      simp only [position,origin,List.length_append,List.length_cons];omega]
  exact r

theorem repeatMarks (d : Nat) (h : Live x s (Sail.idle d++(u++data b::v)))
    (w : Word) (e : k+w.length≤d) :
    beacon x (position (2*d+(u++data b::v).length) d u.length) k w=
      if b then Weave.input w else [] := by
  induction w generalizing k with
  | nil => cases b <;> rfl
  | cons c w ih =>
    rw [List.length_cons] at e
    have q := project (waitingAt d h (k:=k+1) (by omega)) (waiting b) (by decide) (by decide) c
    rw [Int.natCast_zero,Int.add_zero] at q
    rw [beacon,q,ih (k:=k+1) (by omega)]
    cases b <;> rfl

end Rule30.LampStop.Mask
