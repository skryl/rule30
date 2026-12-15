import Rule30.DoubleTapePentBeatFlow

/-!
One five-literal negative control contains all four leading traces,
the full seam, and a complete period of the stock. The last release
of the first four slots has a successor even in the finite control.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
set_option Elab.async false
set_option maxRecDepth 8192

def control : Stream := fun i => loop (decide (i=2 ∨ i=3)) (decide (i=1 ∨ i=3))
def reference := Flash.input control 5 3
def endless := Stream.input control 3

theorem control_binary : Binary control := fun _ => ⟨_,_,rfl⟩

private theorem one (i : Fin 4) : Stream.state control 3 (i.val+1)≠0 := by
  decide +revert +kernel

theorem control_negative (r : Bool) (t i : Nat) : ¬Hit control 3 r t i := by
  intro h
  by_cases l : i<4
  · exact one ⟨i,l⟩ h.2.2
  have e := h.1
  rw [control,(lengths _ _).1,show decide (i=2 ∨ i=3)=false from decide_eq_false (by omega)] at e
  exact absurd e (by decide)

theorem negative (r : Bool) (t : Nat) : ¬hears r reference t := by
  rw [reference,report control_binary]
  exact fun ⟨i,_,h⟩ => control_negative r t i h

theorem endless_negative (r : Bool) (t : Nat) : ¬hears r endless t := by
  rw [endless,live control_binary]
  exact fun ⟨i,h⟩ => control_negative r t i h

def Control (x : Row) := ∀ i,i<4 → Loaded control 3 x i true

theorem endless_control : Control endless := fun i _ => control_binary.ready _ i

theorem reference_control : Control reference := by
  intro i l
  have a := Flash.prepared control 5 3 (show i≤5 by omega)
  obtain ⟨e,b,g⟩ := control_binary (i+1)
  refine ⟨a.2,_,a.current (by omega),e,b,Flash.floor control 5 (i+2),?_⟩
  rw [Flash.floor,show 5-(i+1)=5-(i+2)+1 by omega,Flash.load,g]
  exact fun _ _ => rfl

def samples (a : Nat → Bool) (t k : Nat) := fun i : Fin k => a (t+i.val)
def found (x : Row) {k : Nat} (w : Fin k → Bool) := ∃ t,t<25534 ∧ samples (trace x) t k=w

variable {x : Row} {e b : Bool} {q : State} {t : Nat}

theorem standard (nz : q≠0) (e b next : Bool) (t : Nat) :
    clock e b q next t=clock e b 1 next t := by
  simp only [clock,strip,pulse,nz,show (1:State)≠0 by decide]

theorem Control.has (a : Control x) (e b : Bool) (l : t<period e) :
    found x (samples (clock e b 1 true) t 11) := by
  let i := 2*e.toNat+b.toNat
  have m : i<4 := by unfold i;cases e <;> cases b <;> decide
  have g : control i=loop e b := by unfold i;cases e <;> cases b <;> rfl
  have bound : Stream.clock control i+period e≤25534 := by
    unfold i;cases e <;> cases b <;> decide +kernel
  refine ⟨Stream.clock control i+t,by omega,?_⟩
  funext j
  rw [samples,samples,Nat.add_assoc,(a i m).view g (by omega),standard (one ⟨i,m⟩)]

theorem Control.stock (a : Control x) (e : Bool) (t : Nat) :
    found x (samples (plain e) t 11) := by
  have hi := times e
  let u := 1010+t%101
  have w : u≤1110 ∧ 1010≤u := by dsimp [u];omega
  rw [show samples (plain e) t 11=samples (clock e false 1 true) (delay e+u) 11 from ?_]
  · exact a.has _ _ (by omega)
  funext i
  rw [samples,samples,clock,if_neg (by omega),strip,if_neg (by omega),if_neg (by omega),
    quiet _ _ _ (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,plain,plain,Compass.stock,Compass.stock]
  apply bit.same
  unfold u
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
