import Rule30.BobbinRelayRailTwinLive

/-!
A single bit at ray 46 chooses the forward marker. A common suffix
is loaded once, and after 29 ordinary ticks both runs have the
same rear profile and the exact desired suffix at the reference row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def seed (b : Bool) (s : Tape) :=
  Rec.concat (head b).testBit 80 (Repeat.unscan (Short.line 1) s)

def frame (b : Bool) (s : Tape) := steps (seed b s) 29

theorem changed (b v : Bool) (s : Tape) : replace (seed b s) 46 (!v)=seed v s := by
  have same (b v : Bool) (i : Fin 80) :
      i.val≠46 → (head b).testBit i.val=(head v).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace,seed,seed,Rec.concat,Rec.concat]
  split
  · subst i
    cases v <;> rfl
  split
  · exact same b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem raw (b : Bool) (s : Tape) : seed b s 46=(!b) := by cases b <;> rfl

def fits (l : Nat) : Nat → Trace → Bool
  | _,[] => true
  | w,t::a => readEnd l w == t && fits l (Repeat.nextBits cold w) a

theorem fits_ok {x : Tape} {l w : Nat} {a : Trace} (p : Window x 0 (l+2) w.testBit)
    (e : fits l w a=true) : Future x (l+2) a := by
  induction a generalizing x w with
  | nil => rfl
  | cons t a ih =>
    rw [fits,Bool.and_eq_true,beq_iff_eq] at e
    rw [future_cons]
    have q := emit p
    rw [Nat.zero_add] at q
    exact ⟨q.trans e.1,ih (move p) e.2⟩

theorem lit (b : Bool) : fits 78 (head b) ((Short.line 1).reverse++marker b)=true := by
  cases b <;> decide +kernel

theorem split {x : Tape} {n : Nat} {u a : Trace} (p : Future x n (u.reverse++a)) :
    At (steps x u.length) n u ∧ Future (steps x u.length) n a := by
  unfold Future at p
  rw [List.length_append,List.length_reverse,steps_add,Nat.add_comm u.length a.length,
    Profile.join,reverse_cancel,List.reverse_append,List.reverse_reverse] at p
  have e := List.append_inj p ((size _ _ _).trans List.length_reverse.symm)
  exact ⟨e.2,e.1⟩

theorem prepared (b : Bool) (s : Tape) :
    At (frame b s) 80 (Short.line 1) ∧ Future (frame b s) 80 (marker b) ∧
    drop (frame b s) 80=s := by
  have p : Window (seed b s) 0 (78+2) (head b).testBit := by
    intro i hi
    rw [Nat.zero_add,seed,Rec.concat,if_pos hi]
  obtain ⟨h,f⟩ := split (fits_ok p (lit b))
  refine ⟨h,f,?_⟩
  change trace (steps (seed b s) 29) 80 29=Short.line 1 at h
  rw [frame,Repeat.before,h,seed,Rec.tail,Repeat.packed]

theorem setup (b : Bool) (s : Tape) : Ready (frame b s) 80 pulse 0 (marker b) := by
  obtain ⟨h,f,_⟩ := prepared b s
  exact ⟨rfl,(Short.extra h).1,rfl,f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
