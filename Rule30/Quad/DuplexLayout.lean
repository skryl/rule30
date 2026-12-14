import Rule30.Quad.DuplexRetain

/-!
Place arbitrary data and instructions at a finite sequence of
archive locations. Between them, XOR with zero carries the command
through unchanged. The cost of this layout grows extremely rapidly.
-/
namespace Rule30.Quad.Duplex
open Ruler

def gap (i : Nat) := 2^(36*level i+59)-1

def layout (i : Nat) : List Op → List Op
  | [] => []
  | g::gs => g :: (if gs.isEmpty then [] else List.replicate (gap i) idle ++ layout (i+1) gs)

variable {i m n : Nat}

theorem cue_add (w : List Op) (q : Bool) (a b : Nat) :
    cue w q (a+b)=cue (w.drop a) (cue w q a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [←Nat.add_assoc,cue,cue,ih]
    simp only [instr,List.drop_drop]

private theorem holds (n : Nat) (w : List Op) (q : Bool) :
    cue (List.replicate n idle ++ w) q n=q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Nat.add_comm,cue_add]
    have a : cue (idle :: (List.replicate n idle ++ w)) q 1=q := by rw [cue,cue,instr,List.drop_zero,head];cases q <;> decide
    rw [a]
    exact ih

private theorem distance (i : Nat) : level (i+1)=level i+(1+gap i) := by
  rw [level,gap,Nat.add_comm 1,Nat.sub_add_cancel (Nat.pow_pos (by decide))]

theorem layout_head (i : Nat) (w : List Op) : head (layout i w)=head w := by
  cases w <;> rfl

private theorem remainder (i : Nat) (w : List Op) (e : 1<w.length) :
    (layout i w).drop 1=List.replicate (gap i) idle ++ layout (i+1) (w.drop 1) := by
  cases w with
  | nil => simp at e
  | cons g gs =>
    cases gs with
    | nil => simp at e
    | cons h hs => rfl

private theorem carry (i : Nat) (w : List Op) (q : Bool) (e : 1<w.length) :
    cue (layout i w) q (1+gap i)=eval (head w).f (head w).d q := by
  rw [cue_add,cue,cue,instr,List.drop_zero,layout_head,remainder _ _ e,holds]

theorem scattered (q : Bool) (w : List Op) (e : i<w.length) :
    (layout 0 w).drop (level i)=layout i (w.drop i) ∧
    cue (layout 0 w) q (level i)=cue w q i := by
  induction i with
  | zero => simp [level,cue]
  | succ i ih =>
    have z := ih (by omega)
    have l : 1<(w.drop i).length := by rw [List.length_drop];omega
    rw [distance,←List.drop_drop,cue_add,z.1,z.2,carry _ _ _ l,←List.drop_drop,
      remainder _ _ l,List.drop_drop]
    constructor
    · simp
    rfl

theorem assigned (w : List Op) (e : i<w.length) : instr (layout 0 w) (level i)=instr w i := by
  rw [instr,(scattered false w e).1,layout_head]
  rfl

theorem recorded (q : Bool) (w : List Op) (h : i<w.length) (e : i≤m) :
    Visit (frame (initial q (layout 0 w)) (epoch m)) (slot i)
      (instr w i) (instr (layout 0 w) (level i+1)) (cue w q i) := by
  have a := archive q (layout 0 w) e
  rwa [(scattered q w h).2,assigned w h] at a

theorem chained (q : Bool) (w : List Op) (h : i+1<w.length) (e : i+1≤m) :
    let x := initial q (layout 0 w)
    let t := epoch m-epoch (i+1)+epoch i
    let g := instr w i
    t+13<epoch m ∧ frame x (epoch m+11) (slot (i+1))=
      eval g.f (frame x (t+2) (slot i-2)) (frame x (t+13) (slot i-4) ^^ (code g.f).e) := by
  dsimp only
  have a := (recorded q w h e).control
  have p := (recorded q w (i:=i) (by omega) (Nat.le_refl i))
  have d := p.written.1
  have b := congrArg Receipt.e p.after
  change frame (frame (initial q (layout 0 w)) (epoch i)) 13 (slot i-4)=
    ((code (instr w i).f).e ^^ cue w q i) at b
  rw [←add] at a b d
  have l := epoch_gap (show i<i+1 by omega)
  have r := epoch_le e
  have v := slot_order (show i≤i+1 by omega)
  rw [a,Nat.add_assoc,Nat.add_assoc (epoch m-epoch (i+1)) (epoch i) 2,
    replay (fixed _ _) e (epoch i+2) _ (by omega),
    replay (fixed _ _) e (epoch i+13) _ (by omega),d,b]
  have u : ((code (instr w i).f).e ^^ cue w q i ^^ (code (instr w i).f).e)=cue w q i := by
    simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  rw [u]
  exact ⟨by omega,rfl⟩

theorem carries_edits (q : Bool) (w : List Op) (a : Edits) (h : i+1<w.length) :
    let g := instr w i
    futureCue q (layout 0 w) a i (level (i+1))=
      eval g.f (g.d ^^ a.d i) (cue w q i ^^ a.c i ^^ a.e i) := by
  have b : i<w.length := by omega
  have e : 1<(w.drop i).length := by rw [List.length_drop];omega
  rw [futureCue,←List.drop_drop,(scattered q w b).1,remainder _ _ e,distance,
    show level i+(1+gap i)-(level i+1)=gap i by omega,holds,delivered,
    (scattered q w b).2,assigned _ b]

end Rule30.Quad.Duplex
