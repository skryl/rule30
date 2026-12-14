import Rule30.ForwardBorrowSweep

/-!
At scan four a later read sees the same two addresses as before.
The second selected write toggles precisely the initially selected
cell again. A separate comparison allows both intermediate bits to
be arbitrary. With a cleared high input bit, the final high bit drives
the next address even under this substitution.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan RingScan.Carry
open Storage (Script select toggle)

def middle (s : Bool) (d : Pair) : Pair := ⟨d.a,(s || d.a) ^^ d.b⟩

def control (s : Bool) (d r : Pair) :=
  if !s && d.b then d.a && !r.b else (toggle s r).b

theorem repeat_write (s : Bool) (d : Pair) :
    toggle s (middle s d)=update s d ∧ control s d (middle s d)=select s d := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide

theorem from_high (s : Bool) (d r : Pair) (h : d.b=false) :
    control s d r=(toggle s r).b := by simp [control,h]

def fourth (s : Bool) (d : Pair) (j : Nat) :=
  let z : Nat := match s,d.a,d.b with
    | false,false,false => 0x31241628d787e8
    | false,false,true => 0x312418925d47e8
    | false,true,false => 0x31241628d76a43
    | false,true,true => 0x312418925e2a43
    | true,false,false => 0x31241633bbfea6
    | true,false,true => 0x31241400073ea6
    | true,true,false => 0x31241633bbfea5
    | true,true,true => 0x31241400073ea5
  z.testBit j

set_option maxHeartbeats 2200000 in
theorem build (s : Bool) (d : Pair) :
    read (fourth s d) 0=middle s d ∧
    ∀ j : Fin 54,(walk (higher s) (loaded s d) (j.val+1)).a.bit=fourth s d j.val := by
  rcases d with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 2200000 in
theorem repeat_reader (s : Bool) (d r : Pair) :
    let w := Loop.walks (higher s).q (write (fourth s d) 0 r)
    (w 54=root (control s d r) false ∨ w 54=root (control s d r) true) ∧
    (⟨(w 1).y.bit,(w 15).y.bit⟩ : Pair)=toggle s r ∧
    (w 43).y.bit=control s d r ∧ (w 54).y.bit=control s d r := by
  rcases d with ⟨a,b⟩
  rcases r with ⟨x,y⟩
  cases s <;> cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

structure Repeat (x : Tape) (i : Nat) (s : Bool) (d r : Pair) : Prop where
  data : read x i=toggle s r
  flag : x (i+42)=control s d r
  sent : x (i+53)=control s d r

variable {x y : Tape} {i n : Nat} {s : Bool} {d : Pair} {p : Script}

theorem Packet.middle_bits (a : Packet x i s d y) (j : Nat) (b : j<54) :
    passes x 4 (i+j)=fourth s d j := by
  change (cursor (passes x 3) (i+j+1)).a.bit=_
  rw [Nat.add_assoc,segment _ (loaded s d) _ _ _ a.control (fun k t => a.contents k (by omega))]
  exact (build s d).2 ⟨j,b⟩

theorem Packet.middle_data (a : Packet x i s d y) :
    read (passes x 4) i=middle s d := by
  have z : passes x 4 i=fourth s d 0 := a.middle_bits 0 (by decide)
  rw [read,z,a.middle_bits _ (by decide)]
  exact (build s d).1

theorem Packet.again (a : Packet x i s d y) (r : Pair) :
    let u := write (passes x 4) i r
    Repeat (passes u 2) i s d r ∧
    (∃ z,track u (i+54)=root (Borrow.control s d r) z) ∧ Loop.drop u (i+54)=y := by
  let u := write (passes x 4) i r
  have t : track u (0+i)=track (passes x 4) (0+i) :=
    Loop.first_block (x:=u) (y:=passes x 4) (i:=0) (j:=0) rfl i
      (fun j h => outside (passes x 4) i r (0+j) (by omega) (by omega))
  rw [Nat.zero_add] at t
  have q : track u i=(higher s).q := t.trans (congrArg Four.q a.control)
  have e (j : Nat) (t : j<54) : u (i+j)=write (fourth s d) 0 r j := by
    simp [u,write,replace,a.middle_bits j t]
  have w (j : Nat) (h : j≤54) :
      track u (i+j)=Loop.walks (higher s).q (write (fourth s d) 0 r) j :=
    Loop.movement _ _ _ _ _ q (fun k t => e k (by omega))
  have f := repeat_reader s d r
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · change read (passes u 2) i=_
    rw [read,Loop.previous_bit,Loop.previous_bit,Nat.add_assoc,w _ (by decide),w _ (by decide)]
    exact f.2.1
  · change passes u 2 (i+42)=_
    rw [Loop.previous_bit,Nat.add_assoc,w _ (by decide)]
    exact f.2.2.1
  · change passes u 2 (i+53)=_
    rw [Loop.previous_bit,Nat.add_assoc,w _ (by decide)]
    exact f.2.2.2
  · rcases f.1 with g | g
    · exact ⟨false,(w _ (by decide)).trans g⟩
    exact ⟨true,(w _ (by decide)).trans g⟩
  funext j
  rw [Loop.drop,outside _ _ _ _ (by omega) (by omega)]
  exact congrFun a.transfer.2.2 j

theorem Ready.again (a : Ready x p i s) (r : Pair) :
    Ready (write (passes x 4) (port i) r) p (i+1) (control s (p i) r) := by
  constructor <;> rw [distance]
  · exact (a.packet.again r).2.1
  exact (a.packet.again r).2.2

variable (h : Pair) (p : Script)

theorem middle_row (a : i≤n) :
    read (frame (seed h p) n i 2) (port i)=middle (address h p i) (p i) :=
  (read_eq (fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega))))).trans
    (active h p i).packet.middle_data

theorem physical_high (a : i≤n) (b : (p i).b=false) :
    let x := frame (seed h p) n i 0
    x (port i+53)=(read x (port i)).b ∧
    First x (i+1) (read x (port i)).b (p (i+1)) := by
  have r := repeat_write (address h p i) (p i)
  have t := r.2
  rw [from_high _ _ _ b,r.1] at t
  dsimp only
  rw [(output_row h p a).data,t]
  exact ⟨(output_row h p a).sent,next_row h p a⟩

end Rule30.Twin.Dual.Borrow
