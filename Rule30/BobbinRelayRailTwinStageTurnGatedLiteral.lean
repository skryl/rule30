import Rule30.BobbinRelayRailTwinStageTurnGatedStart

/-!
Each operand occupies exactly two adjacent positive rays in the
initial program. No data-dependent precomputation enters the layout.
Periodic opcodes give a common periodic exterior.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 17000000

def base : Nat :=
  0x367926c22e3c18517911a6fe96204d4ca267cbddbee1dfc2c35da135b4b00ef13d5

def pairBits (c : Bool) := base ||| (c.toNat <<< 156) ||| (c.toNat <<< 157)
def halfWord (c p : Bool) :=
  Rec.concat (pairBits c).testBit 266
    (Repeat.unscan (pulse.take 4) (if p then Race.plus else Race.minus))
def word (q : Code) := Rec.concat (halfWord q.c false) 979 (halfWord q.d true)

variable {x s : Tape} {n : Nat} {c p : Bool} {q : Code}

private theorem joinWindows {u v : Tape} {a b : Nat}
    (h : Window x n a u) (r : Window x (n+a) b v) :
    Window x n (a+b) (Rec.concat u a v) := by
  intro i hi
  rw [Rec.concat]
  split
  · exact h _ (by assumption)
  rw [show n+i=n+a+(i-a) by omega]
  exact r _ (by omega)

private theorem gate (h : Window x n 266 (bits c).testBit)
    (e : trace x n 4=pulse.take 4) :
    Window (passes x 4) n 266 (pairBits c).testBit ∧ trace x (n+266) 4=pulse.take 4 := by
  have r : Repeat.manyBits (pulse.take 4) (pairBits c)%2^266=bits c%2^266 := by
    cases c <;> decide +kernel
  refine ⟨h.cycle e ?_,(h.sweep e).trans ?_⟩
  · intro i
    have g := congrArg (fun v : Nat => v.testBit i.val) r
    simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,
      Bool.true_and] using g
  rw [Primed.walk_take,(steadyBits c).1]

private theorem arm (e : trace x n 4=pulse.take 4) (d : drop x n=partWord c p s) :
    Window (passes x 4) n 979 (halfWord c p) ∧ trace x (n+979) 4=pulse.take 4 ∧
    drop x (n+979)=s := by
  obtain ⟨h,r⟩ := Stage.unpack d
  obtain ⟨t,u⟩ := Stage.unpack r
  obtain ⟨v,a⟩ := gate h e
  have w : Window (passes x 4) (n+266) 713
      (Repeat.unscan (pulse.take 4) (if p then Race.plus else Race.minus)) := by
    apply t.cycle a
    intro i
    rw [Repeat.packed]
  refine ⟨joinWindows v w,(t.sweep a).trans ?_,u⟩
  cases p <;> decide +kernel

private theorem layout (e : trace x n 4=pulse.take 4) (d : drop x n=block q s) :
    Window (passes x 4) n 1958 (word q) ∧ trace x (n+1958) 4=pulse.take 4 ∧
    drop x (n+1958)=s := by
  obtain ⟨h,r,t⟩ := arm (s:=partWord q.d true s) (p:=false) e d
  obtain ⟨u,v,w⟩ := arm r t
  exact ⟨joinWindows h u,v,w⟩

theorem literal (b : Bool) (f : Program) (j : Nat) :
    Window (input b f) (22+1958*j) 1958 (word (f j)) := by
  let y := steps (input b f) 4
  have useAt (k) : trace y (22+1958*k) 4=pulse.take 4 ∧ drop y (22+1958*k)=stock f k := by
    induction k with
    | zero => exact ⟨(placed b f).2.1.incoming,(placed b f).2.2⟩
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (layout ih.1 (ih.2.trans (expose f k))).2
  have t := useAt j
  have r := (layout t.1 (t.2.trans (expose f j))).1
  unfold y at r
  rwa [reverse_cancel] at r

private theorem pin (b p : Bool) (i : Nat) :
    halfWord b p i=if i=156 ∨ i=157 then b else halfWord false p i := by
  have rest (k : Nat) (h : i≠k) : (b.toNat <<< k).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases z : k≤i
    · simp [z,Nat.testBit_lt_two_pow (x:=b.toNat)
        (Nat.lt_of_lt_of_le (show b.toNat<2^1 by cases b <;> decide)
          (Nat.pow_le_pow_right (by decide) (show 1≤i-k by omega)))]
    simp [z]
  by_cases e : i=156 ∨ i=157
  · rcases e with rfl | rfl <;> cases b <;> rfl
  rw [if_neg e,halfWord,halfWord,Rec.concat,Rec.concat]
  split
  · rw [pairBits,Nat.testBit_or,Nat.testBit_or,rest 156 (by omega),rest 157 (by omega),
      Bool.or_false,Bool.or_false]
    rfl
  rfl

theorem wires (b : Bool) (f : Program) (j i : Nat) (l : i<1958) :
    input b f (22+1958*j+i)=
      if i=156 ∨ i=157 then (f j).c else
      if i=1135 ∨ i=1136 then (f j).d else word ⟨false,false⟩ i := by
  rw [literal b f j i l,word,word,Rec.concat,Rec.concat]
  by_cases h : i<979
  · rw [if_pos h,if_pos h,if_neg (show ¬(i=1135 ∨ i=1136) by omega)]
    exact pin _ _ _
  rw [if_neg h,if_neg h,if_neg (show ¬(i=156 ∨ i=157) by omega),pin]
  by_cases v : i=1135 ∨ i=1136
  · rw [if_pos (by omega),if_pos v]
  rw [if_neg (by omega),if_neg v]

theorem periodicInput (b : Bool) (f : Program) (m l : Nat)
    (r : ∀j,m≤j → f (j+l)=f j) :
    ∀i,22+1958*m≤i → input b f (i+1958*l)=input b f i := by
  intro i hi
  let j := (i-22)/1958
  let u := (i-22)%1958
  have h : u<1958 := Nat.mod_lt _ (by decide)
  have e : 22+1958*j+u=i := by unfold j u;omega
  have t : 22+1958*(j+l)+u=i+1958*l := by omega
  rw [←t,literal b f _ _ h,r _ (by unfold j;omega),←literal b f j _ h,e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
