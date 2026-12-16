import Rule30.QueueVetoWindowSiren

/-! Every branch executes a specified run of productive commands.
Even when the decision agrees, two labels of equal width have
different genuine decision-command ages. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def cap (w : Word) := [.low]++pairs w++[.one]++pairs (invert w)
def count (n : Nat) := 2*n+3
def writeAt (n j : Nat) := 16*(4*n+2+j)+8
def moment (w : Word) := age (index w.length) (tape w)

theorem position (w : Word) (j : Nat) (h : j<count w.length) :
    ∃ u, current w (writeAt w.length j)=
      packet tag 2 (some true::some false::plain u) := by
  let n := w.length
  let u : Tiles := cap w++List.replicate j .low
  let v : Tiles := List.replicate (count n-(j+1)) .low++save w
  have k : u.length=4*n+2+j := by
    simp only [u,cap,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,(pairCount _).1,invert,List.length_map];unfold n;omega
  have p : seed w=u++(.low::v) := by
    have e : List.replicate (count n) Tile.low=
        List.replicate j .low++(.low::List.replicate (count n-(j+1)) .low) := by
      have x (l : Nat) : List.replicate (j+l) Tile.low=
          List.replicate j .low++List.replicate l .low := by
        clear k v u h
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]
      rw [←List.replicate_succ,←x,show j+(count n-(j+1)+1)=count n by unfold n;omega]
    change cap w++List.replicate (count n) Tile.low++save w=_
    rw [e];simp only [u,v,List.append_assoc,List.cons_append]
  have g : current w 0=block (read (seed w)) := rfl
  rw [show writeAt w.length j=0+(16*u.length+8) by rw [k];unfold n writeAt;omega]
  rw [Nat.zero_add]
  have z := Siren.add (current w 0) (16*u.length) 8
  change ∃x, after (current w 0) (16*u.length+8)=packet tag 2 (some true::some false::plain x)
  rw [z,g,p,readAppend,group]
  let d := read v++emit u
  change ∃x, after (packet tag 0 (some false::some false::some true::some false::plain d)) 8=_
  rw [show 8=4+4 by rfl,Siren.add,Siren.cycle,List.cons_append,List.cons_append,
    List.cons_append,Siren.cycle,Siren.write,Siren.write]
  exact ⟨d,by simp [Siren.active]⟩

theorem productive (w : Word) (j : Nat) (h : j<count w.length) :
    let i := writeAt w.length j
    i<pass w.length ∧ ∃u, (current w i).tape=true::u ∧
      (current w (i+1)).tape=u++Siren.encode [false] := by
  obtain ⟨u,e⟩ := position w j h
  refine ⟨by unfold writeAt pass initialSize;unfold count at h;omega,?_⟩
  dsimp only
  have p (i : Nat) : current w (i+1)=CTS.next (current w i) := by rw [current,successor]
  rw [p,e]
  refine ⟨_,rfl,?_⟩
  change (CTS.next (Seal.state (Siren.target tag) (4*2)
    (true::false::false::false::Siren.render (some false::plain u)))).tape=_
  rw [Seal.consume]
  rfl

theorem injective {u v : Word} (h : Siren.encode u=Siren.encode v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [Siren.first,Siren.first] at h
      simp only [List.cons.injEq,true_and] at h
      rw [h.1,ih h.2]

theorem distinct {v w : Word} (h : v.length=w.length) (g : moment v=moment w) : v=w := by
  rw [moment,moment,h,age,age] at g
  have m := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g
  have u := Queue.Binary.injective (tape v) (tape w) (by omega)
  have a := congrArg (List.drop 4) (injective u)
  rw [generated,generated] at a
  apply kept
  unfold phase at a
  split at a <;> split at a <;> exact a

end Rule30.QueueVeto.Window
