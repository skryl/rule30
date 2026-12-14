import Rule30.DualCheck

/-!
A packet consists of a thirty-ray instruction word and a fixed
forty-ray output block. After three scans the output block is
exposed. After six scans it holds the next register and the next
instruction is exposed. Both cuts have fixed outgoing scan states.
-/
namespace Rule30.Twin.Dual
open RingScan RingScan.Carry Loop

def put (w : Tape) (n : Nat) (y : Tape) : Tape :=
  fun i => if i<n then w i else y (i-n)

def retreat (y : Tape) := back warm (back cold (back cold y))

def hand (y : Tape) := put emit 40 (retreat y)

def attach (f : Code) (y : Tape) := put (word f) 30 (prepare (hand y))

variable {x y : Tape} {i : Nat} {s : Pair} {f : Code}

theorem suffix_put {w : Tape} {n : Nat} (h : drop x i=put w n y) :
    drop x (i+n)=y := by
  funext j
  rw [drop,Nat.add_assoc]
  have a := congrFun h (n+j)
  rw [drop,put,if_neg (by omega),Nat.add_sub_cancel_left] at a
  exact a

theorem prefix_put {w : Tape} {n : Nat} (h : drop x i=put w n y) :
    ∀ j<n,x (i+j)=w j := fun j a => (congrFun h j).trans (if_pos a)

theorem restore (h : track x i=reset) (e : drop x i=retreat y) :
    drop (passes x 3) i=y :=
  suffix (congrArg Triple.z h)
    (suffix (congrArg Triple.y h) (suffix (congrArg Triple.x h) e))

theorem reads {w : Tape} {q : Triple} {n : Nat} (a : track x i=q)
    (e : ∀ j<n,x (i+j)=w j) :
    ∀ j<n,passes x 3 (i+j)=output q w j := by
  intro j h
  rw [last_bit,Nat.add_assoc,output,movement x w i (j+1) q a (fun _ l => e _ (by omega))]

structure Entry (x : Tape) (i : Nat) (s : Pair) (y : Tape) : Prop where
  register : ∃ u,∀ j<40,x (i+j)=patch u s j
  rest : drop x (i+40)=y

theorem Entry.read (e : Entry x i s y) : ports x i=s := by
  obtain ⟨u,a⟩ := e.register
  rw [ports,a 12 (by decide),a 32 (by decide)]
  exact read_set _ 0 _

theorem Entry.start (e : Entry x i s y) : track x (i+40)=current s := by
  obtain ⟨u,a⟩ := e.register
  exact (movement x _ _ _ _ rfl a).trans (reset_ports _ _ _)

theorem Entry.write (e : Entry x i s y) (v : Pair) : Entry (set x i v) i v y := by
  constructor
  · obtain ⟨u,a⟩ := e.register
    refine ⟨u,fun j h => ?_⟩
    rw [set,a _ h,patch,patch,set,set]
    by_cases b : j=12
    · subst j;simp
    by_cases c : j=32
    · subst j;simp
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  funext j
  rw [drop,untouched _ _ _ _ (by omega) (by omega)]
  exact congrFun e.rest j

theorem Entry.data (e : Entry x i s (attach f y)) :
    ∀ j<30,x (i+40+j)=word f j := prefix_put e.rest

theorem Entry.middle (e : Entry x i s (attach f y)) :
    track (passes x 3) (i+70)=next (applyCode f s) ∧
    drop (passes x 3) (i+70)=hand y := by
  have a := reads e.start e.data
  rw [show i+70=i+40+30 by omega]
  exact ⟨(movement _ _ _ _ _ rfl a).trans (Pack.word_step _ _ _).2,
    preserved ((movement _ _ _ _ _ e.start e.data).trans
      (Pack.word_step _ _ empty).1) (suffix_put e.rest)⟩

theorem Entry.finish (e : Entry x i s (attach f y)) :
    (∀ j<40, passes x 6 (i+70+j)=label (applyCode f s) j) ∧
    drop (passes x 6) (i+70+40)=y := by
  obtain ⟨a,b⟩ := e.middle
  have c := prefix_put b
  rw [show (6:Nat)=3+3 by decide,passes_add]
  refine ⟨?_,restore ((movement _ _ _ _ _ a c).trans (release _)) (suffix_put b)⟩
  exact fun j h => (reads a c j h).trans (emission _ ⟨j,h⟩)

theorem Entry.transfer (e : Entry x i s (attach f y)) :
    Entry (passes x 6) (i+70) (applyCode f s) y := by
  exact ⟨⟨applyCode f s,by rw [label_self];exact e.finish.1⟩,e.finish.2⟩

end Rule30.Twin.Dual
