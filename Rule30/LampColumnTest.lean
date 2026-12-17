import Rule30.LampRelayResult

/-!
The readout inspects one fixed site at eighteen consecutive ticks.
Two of the samples are immaterial. A comparison on a running eight-tick
processor always produces this trace.
-/
namespace Rule30.Quick.LampColumn

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Oldest sample first, the pattern is 10101010010?0?0010. -/
def tap (i : Nat) (v : Bool) : Prop := i=11 ∨ i=13 ∨ v=(0x10255:Nat).testBit i
instance (i : Nat) (v : Bool) : Decidable (tap i v) := by unfold tap;infer_instance

def reads (j : Int) (z : Row) : Prop := ∀ i<18, tap i (run z i j)

def report (z : Row) : Prop := reads 1 z

theorem localTest (z u : Row) (h : ∀ i<18, i≠11 → i≠13 → run z i 1=run u i 1) :
    report z ↔ report u := by
  unfold report reads
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  by_cases p : i=11
  · simp [tap,p]
  by_cases q : i=13
  · simp [tap,q]
  rw [h i l p q]

private def needed (r x : Nat) : Prop :=
  if r=0 then mark x=true else if r=8 then enable x=false else enable x=true

private instance (r x : Nat) : Decidable (needed r x) := by unfold needed;infer_instance

private theorem table : ∀ r : Fin 3, ∀ x : Fin 256, Ready x.val → needed (8*r.val) x.val →
    ∀ i : Fin 8, 8*r.val+i.val<18 →
      tap (8*r.val+i.val) ((sweep x.val i.val).testBit 0) := by decide +kernel

variable {x : Nat}

private theorem block (h : Ready x) (r : Fin 3) (a : needed (8*r.val) x)
    (i : Nat) (l : i<8) (b : 8*r.val+i<18) : tap (8*r.val+i) (run (row x) i 1) := by
  let y := x%2^8
  have p : Agree x y 8 := Agree.truncate x 8
  have q : Ready y := by
    unfold Ready
    rw [←p 0 (by decide),←p 1 (by decide),←p 2 (by decide)]
    exact h
  have c : needed (8*r.val) y := by
    unfold needed mark operand enable
    rw [←p 0 (by decide),←p 2 (by decide),←p 3 (by decide),←p 4 (by decide)]
    exact a
  have f : Agree x y (8-i+i) := by rw [show 8-i+i=8 by omega];exact p
  rw [h.partial i (by omega),edge,Agree.sweep (n:=8-i) (t:=i) f 0 (by omega)]
  exact table r ⟨y,Nat.mod_lt _ (by decide)⟩ q c ⟨i,l⟩ b

theorem emitted (h : Ready x) (e : done x) : report (row x) := by
  have a : enable (Quick.next x)=false := by
    rw [h.update,nand]
    change (!mark x)=false;rw [show mark x=true from e];rfl
  have b : enable (Quick.next (Quick.next x))=true := by rw [h.next.update,a];rfl
  intro i l
  by_cases p : i<8
  · simpa using block h 0 e i p (by simpa)
  by_cases q : i<16
  · rw [show i=8*1+(i-8) by omega,run_add,h.pass]
    exact block h.next 1 a (i-8) (by omega) (by change 8*1+_ < _;omega)
  rw [show i=8*2+(i-16) by omega,run_add,h.round]
  exact block h.next.next 2 b (i-16) (by omega) (by change 8*2+_ < _;omega)

end Rule30.Quick.LampColumn
