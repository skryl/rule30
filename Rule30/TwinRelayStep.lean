import Rule30.TwinRelayPacket
import Rule30.TwinRelaySync

/-!
A live interface has a fixed incoming triple and a literal four-site
command. Replacing only the first command bit preserves the interface.
The payload of each instruction is chosen without knowing the command.
-/
namespace Rule30.Twin.Loop
open RingScan

def attach (c : Instruction) (y : Tape) : Tape := fun i =>
  if i<42 then c.bits i else if i<67 then key (i-42)
  else if i<71 then hand (i-67) else prepare y (i-71)

structure Entry (x : Tape) (i : Nat) (u : Bool) (z : Tape) : Prop where
  control : track x i=bridge
  signal : ∀ r<4,x (i+r)=command u r
  rest : drop x (i+4)=z

variable {x y z : Tape} {i : Nat} {u : Bool} {c : Instruction}

theorem Entry.read (e : Entry x i u z) (j : Nat) : x (i+4+j)=z j :=
  congrFun e.rest j

theorem Entry.bit (e : Entry x i u z) : x i=(!u) := e.signal 0 (by decide)

theorem Entry.start (e : Entry x i u z) : track x (i+4)=ready u :=
  (movement x _ _ _ _ e.control e.signal).trans (route u)

theorem Entry.payload (e : Entry x i u (attach c y)) :
    ∀ j<42,x (i+4+j)=c.bits j :=
  fun j h => (e.read j).trans (if_pos h)

theorem Entry.after (e : Entry x i u (attach c y)) :
    track x (i+46)=ready (c.act u) ∧
    passes x 3 (i+45)=c.act u ∧ passes x 3 (i+11)=c.live u :=
  packet c e.start e.payload

theorem Entry.word (e : Entry x i u (attach c y)) :
    ∀ j<25,x (i+46+j)=key j := by
  intro j h
  rw [show i+46+j=i+4+(42+j) by omega,e.read,attach,if_neg (by omega),
    if_pos (by omega),show 42+j-42=j by omega]

theorem Entry.hand (e : Entry x i u (attach c y)) :
    ∀ j<4,x (i+71+j)=Loop.hand j := by
  intro j h
  rw [show i+71+j=i+4+(67+j) by omega,e.read,attach,if_neg (by omega),
    if_neg (by omega),if_pos (by omega),show 67+j-67=j by omega]

theorem Entry.more (e : Entry x i u (attach c y)) : drop x (i+75)=prepare y := by
  funext j
  rw [drop,show i+75+j=i+4+(71+j) by omega,e.read,attach,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),show 71+j-71=j by omega]

theorem Entry.transfer (e : Entry x i u (attach c y)) :
    Entry (passes x 3) (i+71) (c.act u) y := by
  obtain ⟨a,b⟩ := send e.after.1 e.word
  have v : track x (i+71)=ready (c.act u) := a
  refine ⟨?_,?_,?_⟩
  · exact (movement _ _ _ _ _ rfl b).trans (sync _ _)
  · intro j h
    rw [last_bit,Nat.add_assoc,movement x Loop.hand _ _ _ v
      (fun _ g => e.hand _ (by omega)),branch _ _ h]
  exact preserved ((movement _ _ _ _ _ v e.hand).trans (change _)) e.more

theorem Entry.replace (e : Entry x i u z) (v : Bool) :
    Entry (RingScan.replace x i (!v)) i v z := by
  have z₀ (n : Nat) : state (passes (RingScan.replace x i (!v)) n) i=state (passes x n) i := by
    apply before
    intro k h
    induction n generalizing k with
    | zero => exact if_neg (by omega)
    | succ n ih => rw [passes,passes];exact same_prefix ih _ h
  refine ⟨?_,?_,?_⟩
  · rw [← e.control,track,track]
    have a : state (RingScan.replace x i (!v)) i=state x i := z₀ 0
    have b : state (scan (RingScan.replace x i (!v))) i=state (scan x) i := z₀ 1
    have d : state (scan (scan (RingScan.replace x i (!v)))) i=state (scan (scan x)) i := z₀ 2
    rw [a,b,d]
  · intro j h
    cases j with
    | zero => exact if_pos rfl
    | succ j =>
      rw [RingScan.replace,if_neg (by omega),e.signal _ h]
      cases j <;> rfl
  funext j
  rw [drop,RingScan.replace,if_neg (by omega)]
  exact e.read j

end Rule30.Twin.Loop
