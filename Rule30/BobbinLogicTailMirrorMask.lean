import Rule30.BobbinLogicTailMirrorRead

/-! Every Boolean predicate of the generated age modulo five has
a fixed marker word. Both independent timers must fire for any
accepting residue to exhaust the original binary source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Mask
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def haltAt (m : Fin 32) (r : Digit) := m.val.testBit r.val

/-- A positive proof describes the empty state. A negative proof
enters a live alphabet or reaches a nonempty fixed point. -/
def checks (s : State) (b : Bool) : Prop :=
  if b then s.ones=[] else s.ones≠[] ∧
    (turn s=s ∨ (fixed s.write ∧ ∀d∈s.ones,Safe s.write d))
instance (s : State) (b : Bool) : Decidable (checks s b) := by unfold checks;infer_instance

theorem correct (s : State) (b : Bool) (h : checks s b) : drains s ↔ b=true := by
  cases b with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨0,h⟩⟩
  | false =>
    obtain ⟨e,t|⟨g,u⟩⟩ := h
    · have a (n : Nat) : turns s n=s := by
        induction n with
        | zero => rfl
        | succ n ih => rw [turns,ih,t]
      exact iff_of_false (by rintro ⟨n,d⟩;rw [a] at d;contradiction) (by decide)
    exact iff_of_false (live g u e) (by decide)

structure Row where
  data : Tape
  steps : List Nat

def Valid (m : Fin 32) (r : Row) : Prop :=
  r.data≠[] ∧ (∀d∈r.data,West d) ∧ ∀i : Digit,
    checks (turns (watch i.val 1 r.data) (r.steps[i.val]!)) (haltAt m i)
instance (m : Fin 32) (r : Row) : Decidable (Valid m r) := by unfold Valid;infer_instance

def row : (m : Fin 32) → {r : Row // Valid m r}
  | 0 => ⟨⟨[0,2,0,2],[2,4,0,1,2]⟩,by decide +kernel⟩
  | 1 => ⟨⟨[0,0],[1,3,0,7,0]⟩,by decide +kernel⟩
  | 2 => ⟨⟨[2],[0,1,3,0,0]⟩,by decide +kernel⟩
  | 3 => ⟨⟨[0,2],[2,7,0,4,0]⟩,by decide +kernel⟩
  | 4 => ⟨⟨[2,2],[0,1,5,5,0]⟩,by decide +kernel⟩
  | 5 => ⟨⟨[0],[1,10,2,0,0]⟩,by decide +kernel⟩
  | 6 => ⟨⟨[0,0,2,0],[1,4,5,14,28]⟩,by decide +kernel⟩
  | 7 => ⟨⟨[2,0,2,0,0,0],[4,10,9,5,3]⟩,by decide +kernel⟩
  | 8 => ⟨⟨[0,0,0,2,0],[1,2,3,13,2]⟩,by decide +kernel⟩
  | 9 => ⟨⟨[0,0,0,0],[1,4,0,5,7]⟩,by decide +kernel⟩
  | 10 => ⟨⟨[2,0,0,0],[1,3,0,13,9]⟩,by decide +kernel⟩
  | 11 => ⟨⟨[2,2,0,0],[9,9,0,6,3]⟩,by decide +kernel⟩
  | 12 => ⟨⟨[0,0,0,0,0,2,2],[1,4,5,13,5]⟩,by decide +kernel⟩
  | 13 => ⟨⟨[0,2,2],[2,0,9,4,2]⟩,by decide +kernel⟩
  | 14 => ⟨⟨[2,2,0,2,0,0,2],[2,13,6,17,3]⟩,by decide +kernel⟩
  | 15 => ⟨⟨[0,0,2,0,0,2,2,2],[6,16,4,16,1]⟩,by decide +kernel⟩
  | 16 => ⟨⟨[0,0,2],[4,0,2,7,6]⟩,by decide +kernel⟩
  | 17 => ⟨⟨[0,0,0,2,0,2,0],[4,5,3,5,7]⟩,by decide +kernel⟩
  | 18 => ⟨⟨[2,0,2,0,2],[2,3,2,3,6]⟩,by decide +kernel⟩
  | 19 => ⟨⟨[2,0,0,2],[9,3,0,2,8]⟩,by decide +kernel⟩
  | 20 => ⟨⟨[0,0,2,2,0,0],[8,7,8,1,6]⟩,by decide +kernel⟩
  | 21 => ⟨⟨[0,0,2,0,0],[5,6,9,2,11]⟩,by decide +kernel⟩
  | 22 => ⟨⟨[2,2,2],[0,4,8,13,7]⟩,by decide +kernel⟩
  | 23 => ⟨⟨[0,0,0,0,2,0],[3,19,12,0,9]⟩,by decide +kernel⟩
  | 24 => ⟨⟨[2,0,0,0,0,2,2],[1,3,5,7,9]⟩,by decide +kernel⟩
  | 25 => ⟨⟨[0,2,0,2,0],[5,5,2,5,7]⟩,by decide +kernel⟩
  | 26 => ⟨⟨[2,0,2,2,0,2],[8,4,4,8,5]⟩,by decide +kernel⟩
  | 27 => ⟨⟨[2,2,0],[3,5,17,5,3]⟩,by decide +kernel⟩
  | 28 => ⟨⟨[0,0,2,0,0,0],[12,15,8,8,7]⟩,by decide +kernel⟩
  | 29 => ⟨⟨[0,0,0],[1,0,8,4,8]⟩,by decide +kernel⟩
  | 30 => ⟨⟨[2,0,2,2,0,0,0,2,2,0,0],[3,19,35,11,8]⟩,by decide +kernel⟩
  | 31 => ⟨⟨[2,2,2,2,0,2,0,0,2,0,0],[4,17,14,24,15]⟩,by decide +kernel⟩
  | ⟨_+32,h⟩ => by omega

def data (m : Fin 32) := (row m).val.data

theorem normalize (w : Tape) (p : Digit) (n : Nat) :
    watch n p w=watch (phase n).val p w := by
  have g : phase (phase n).val=phase n := Fin.ext (Nat.mod_eq_of_lt (phase n).isLt)
  induction w generalizing p with
  | nil => rfl
  | cons d w ih => simp only [watch,g,ih]

theorem read (m : Fin 32) (n : Nat) :
    drains (watch n 1 (data m)) ↔ haltAt m (phase n)=true := by
  rw [normalize,Depth.drop _ ((row m).val.steps[(phase n).val]!)]
  exact correct _ _ ((row m).property.2.2 (phase n))

theorem binary (m : Fin 32) (n : Nat) (a b : Bool) :
    (∃t,line source (tape (data m) n a b) t=[]) ↔
      a=true ∧ b=true ∧ haltAt m (phase (n+1))=true := by
  obtain ⟨e,h,_⟩ := (row m).property
  rw [Fifo.halt,tape,Energy.install]
  change drains (start (data m) n a b) ↔ _
  cases a <;> cases b
  · exact iff_of_false (other h e _ _ _ rfl) (fun g => Bool.false_ne_true g.1)
  · exact iff_of_false (other h e _ _ _ rfl) (fun g => Bool.false_ne_true g.1)
  · exact iff_of_false (other h e _ _ _ rfl) (fun g => Bool.false_ne_true g.2.1)
  rw [Depth.drop _ (3*(n+1)+2),result (w:=data m) h]
  exact (read m (n+1)).trans (by simp)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Mask
