import Rule30.Quad.DuplexBank

/-!
At the next simultaneous returns each modified pair is still
available and governs its own receiving address. The leading
result also continues through the entire remaining program.
-/
namespace Rule30.Quad.Duplex
open Ruler

def delivered (q : Bool) (w : List Op) (a : Edits) (i : Nat) :=
  let g := instr w (level i)
  eval g.f (g.d ^^ a.d i) (cue w q (level i) ^^ a.c i ^^ a.e i)

def futureCue (q : Bool) (w : List Op) (a : Edits) (n k : Nat) :=
  cue (w.drop (level n+1)) (delivered q w a n) (k-(level n+1))

variable {i m n k : Nat}

theorem retained (q : Bool) (w : List Op) (a : Edits) (h : i≤n) (e : n≤m) :
    let y := frame (modified q w a n) (epoch m-epoch n)
    let g := instr w (level i)
    let d := g.d ^^ a.d i
    let c := cue w q (level i) ^^ a.c i
    inspect y (slot i)=expect (d ^^ !c) ((code g.f).e ^^ c ^^ a.e i)
      (delivered q w a i) (instr w (level i+1)) := by
  have z := reset (modified_fixed q w a n) e
  have l := slot_order h
  have b := replay (fixed q w) h (epoch i)
  rw [Nat.sub_add_cancel (epoch_le h)] at b
  have p := ((start q w).run (level i)).receipt (a.d i) (a.c i) (a.e i)
  rw [List.drop_drop] at p
  refine (inspect_copy (x:=finalWrite (frame (initial q w) (epoch i))
    (slot i) (a.d i) (a.c i) (a.e i)) ?_).trans p
  intro k lo hi
  exact (z k (by omega)).trans (marked_copy a h b lo hi)

theorem resume (q : Bool) (w : List Op) (a : Edits) (n : Nat) :
    Machine (frame (modified q w a n) 9) (slot n-36) (code (instr w (level n)).f).bias
      (delivered q w a n) (w.drop (level n+1)) := by
  let x := frame (initial q w) (epoch n)
  have h := (start q w).run (level n)
  have b : ∀ lo,Changes (frame x 2) (layer x a n) (slot n) (a.d n) (a.c n) lo := by
    simpa only [Int.add_zero,layer] using
      patch_last (frame x 2) a.d a.c (p:=0) (by decide) (by decide) n
  have s := h.substitute b
  have g : ∀ lo,Changes (frame (frame (layer x a n) 9) 2)
      (modified q w a n) (slot n-18) false (a.e n) lo := by
    rw [←add]
    exact patch_last (frame (layer x a n) 11) (fun _ => false) a.e
      (p:=-18) (by decide) (by decide) n
  have y := s.substitute g
  rw [List.drop_drop] at y
  exact y

theorem advanced (q : Bool) (w : List Op) (a : Edits) (e : level n<k) :
    Machine (frame (modified q w a n) (22*k-(epoch n+13))) (cursor 0 k)
      (polarity (w.drop (level n+1)) (code (instr w (level n)).f).bias (k-(level n+1)))
      (futureCue q w a n k) (w.drop k) := by
  have z := (resume q w a n).run (k-(level n+1))
  rw [←add,show 9+22*(k-(level n+1))=22*k-(epoch n+13) by unfold epoch;omega,
    show cursor (slot n-36) (k-(level n+1))=cursor 0 k by unfold slot cursor;omega,
    List.drop_drop,Nat.add_sub_of_le e] at z
  exact z

theorem extended (q : Bool) (w : List Op) (a : Edits) (h : n<i) (e : i≤m) :
    Visit (frame (modified q w a n) (epoch m-(epoch n+13))) (slot i)
      (instr w (level i)) (instr w (level i+1)) (futureCue q w a n (level i)) := by
  have y := (advanced q w a (level_lt h)).visit
  rw [List.drop_drop] at y
  apply y.copy
  have b := replay (modified_fixed q w a n) e (epoch i-(epoch n+13))
  have lo := epoch_gap h
  have hi := epoch_le e
  rw [show epoch m-epoch i+(epoch i-(epoch n+13))=epoch m-(epoch n+13) by omega] at b
  exact b

end Rule30.Quad.Duplex
