import Rule30.Quad.AmpSweep

/-!
Scatter arbitrary finite data records onto the sparse addresses.
Intermediate packets preserve the command. Thus the very next
archived selection depends directly on the preceding archived write.
This effective compiler has extremely large gaps between records.
-/
namespace Rule30.Quad.Amp
open Ruler

def hold : Op := ⟨false,false,false⟩

def gap (i : Nat) := 2^(14*level i+13)-1

def layout (i : Nat) : List Op → List Op
  | [] => []
  | g::gs => g :: (if gs.isEmpty then [] else List.replicate (gap i) hold ++ layout (i+1) gs)

variable {i m n : Nat}

theorem cue_add (w : List Op) (q : Bool) (a b : Nat) :
    cue w q (a+b)=cue (w.drop a) (cue w q a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [←Nat.add_assoc,cue,cue,ih]
    simp only [instr,List.drop_drop]

private theorem holds (n : Nat) (w : List Op) (q : Bool) :
    cue (List.replicate n hold ++ w) q n=q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Nat.add_comm,cue_add]
    simpa [cue,instr,head,hold,Op.next] using ih

private theorem distance (i : Nat) : level (i+1)=level i+(1+gap i) := by
  rw [level,gap,Nat.add_comm 1,Nat.sub_add_cancel (Nat.pow_pos (by decide))]

theorem layout_head (i : Nat) (w : List Op) : head (layout i w)=head w := by
  cases w <;> rfl

private theorem cut (i : Nat) (w : List Op) (e : 1<w.length) :
    (layout i w).drop (1+gap i)=layout (i+1) (w.drop 1) := by
  cases w with
  | nil => simp at e
  | cons g gs =>
    cases gs with
    | nil => simp at e
    | cons h hs =>
      rw [layout,←List.drop_drop]
      simp

private theorem carry (i : Nat) (w : List Op) (q : Bool) (e : 1<w.length) :
    cue (layout i w) q (1+gap i)=(head w).next q := by
  rw [cue_add,cue,cue,instr,List.drop_zero,layout_head]
  cases w with
  | nil => simp at e
  | cons g gs =>
    cases gs with
    | nil => simp at e
    | cons h hs => exact holds (gap i) (layout (i+1) (h::hs)) (g.next q)

theorem scattered (q : Bool) (w : List Op) (e : i<w.length) :
    (layout 0 w).drop (level i)=layout i (w.drop i) ∧
    signal (layout 0 w) q i=cue w q i := by
  unfold signal
  induction i with
  | zero => simp [level,cue]
  | succ i ih =>
    have z := ih (by omega)
    have l : 1<(w.drop i).length := by rw [List.length_drop];omega
    rw [distance,←List.drop_drop,cue_add,z.1,z.2,cut _ _ l,carry _ _ _ l,List.drop_drop]
    exact ⟨rfl, rfl⟩

theorem recorded (q : Bool) (w : List Op) (h : i<w.length) (e : i≤m) :
    Station (frame (initial q (layout 0 w)) (epoch m)) (slot i) (cue w q i)
      (instr w i) (receiver (layout 0 w) i) := by
  have z := scattered q w h
  have a := archive q (layout 0 w) e
  rw [z.2,record,instr,z.1,layout_head] at a
  exact a

/-- The archived selector is the previous record's literal write
with its local mask. For each replay, the write precedes the read. -/
theorem chained (q : Bool) (w : List Op) (h : i+1<w.length) (e : i+1≤m) :
    let x := initial q (layout 0 w)
    let t := epoch m-epoch (i+1)+(epoch i+2)
    t<epoch m ∧ frame x (epoch m) (slot (i+1))=(frame x t (slot i-4) ^^ (instr w i).z) := by
  dsimp only
  have a := (recorded q w h e).armed.port.bits.1
  have b := (recorded q w (i:=i) (by omega) (Nat.le_refl i)).armed.write.2
  have d := epoch_gap (show i<i+1 by omega)
  have l := epoch_le e
  have u := slot_order (show i≤i+1 by omega)
  rw [←add] at b
  rw [a,replay (cap _ _).fixed e _ _ (by omega),b]
  exact ⟨by omega,rfl⟩

end Rule30.Quad.Amp
