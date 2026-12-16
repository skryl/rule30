import Rule30.DrumPitchLogicIntakeTreeDates

/-! The live triple card sends the same bit on all three outlets.
Each outlet is an actual lamp socket. At the end the packet keeps
the bit and the incoming phase XOR that bit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def card : Radix.Card := ⟨4,true,2⟩
def opening : Ops := [0,1]++List.replicate 10 2++[3,11]
def repeatOps : Ops := [4,7,1]++List.replicate 11 2++[3,4,11,11]
def launch : Ops := opening++repeatOps++repeatOps++[4,7,15,1]
def outlet (t : Fin 3) := 2+3*t.val
def block (t : Fin 3) := 6*outlet t+2

theorem slots : ∀u,∀k : Fin 9,
    Radix.output card u k.val=(front u && (k.val%3==2)) ∧
    Radix.flag card u k.val=false := by decide

theorem size : launch.length=54 := by decide +kernel

def valid (u : Data) (goal : Label) : Nat → Ops → Label → Bool
  | _,[],s => decide (s=goal)
  | i,q::qs,s =>
    let b := link q s
    b.ok && (b.pin==((i==0) && front u)) && Radix.sample card u i b.lamp &&
      valid u goal (i+1) qs b.next

theorem verified : ∀u,
    valid u (fullState (Delay.advance true u)) 0 launch (entryState u)=true ∧
    codes launch=Socket.seq (beginAt u)++codes (launch.drop 1) := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data}

theorem runOps {s t : Label} {qs : Ops} {k : Nat}
    (h : Held x (codes qs++ys) 20 (word s)) (v : valid u t k qs s=true) :
    Held (stepBy x qs.length) ys 20 (word t) ∧
      ∀i,i<qs.length → Penta.Tern.pin (film x) i=(((k+i)==0) && front u) ∧
        Radix.sample card u (k+i) (Penta.Tern.lamp (film x) i)=true := by
  induction qs generalizing x k s with
  | nil =>
    rw [valid,decide_eq_true_eq] at v
    subst s
    rw [List.length_nil,stepBy_zero]
    exact ⟨h,fun i hi => False.elim (by omega)⟩
  | cons q qs ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [codes,List.append_assoc] at h
    obtain ⟨z,r,w⟩ := arc h v.1.1.1
    have e := ih z v.2
    rw [List.length_cons,show qs.length+1=1+qs.length by omega,stepBy_add]
    refine ⟨e.1,?_⟩
    intro i l
    cases i with
    | zero =>
      rw [Penta.Tern.pin,zero,r,Nat.add_zero,←atLamp,zero,w]
      exact ⟨beq_iff_eq.mp v.1.1.2,v.1.2⟩
    | succ i =>
      have d := e.2 i (by omega)
      rw [place,Penta.Tern.pin,←compose,←atLamp,←compose,show k+1+i=k+(i+1) by omega] at d
      rw [Penta.Tern.pin,←atLamp,show i+1=1+i by omega,show k+(1+i)=k+(i+1) by omega]
      exact d

def Display (y : Row) (u : Data) :=
  y (-1)=front u ∧ y 2=rear u ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
    ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=(front u && (k%3==2)) ∧
      Penta.Tern.lamp y (6*k+3)=false

theorem runSlot (h : Held x (codes launch++ys) 20 (word (entryState u))) :
    Held (stepBy x 54) ys 20 (word (fullState (Delay.advance true u))) ∧ Display (film x) u := by
  have z := runOps h (verified u).1
  rw [size] at z
  rw [(verified u).2,List.append_assoc,(Logic.packet _).1] at h
  have p := Door.pins (openGate (u:=u) h).1
  refine ⟨z.1,p.1,p.2,?_,?_⟩
  · intro i hi r
    have f := (z.2 i r).1
    simpa [show (i==0)=false from beq_eq_false_iff_ne.mpr (by omega)] using f
  intro k l
  have b := (z.2 (6*k+2) (by omega)).2
  have c := (z.2 (6*k+3) (by omega)).2
  simp [Radix.sample,show (6*k+2)/6=k by omega,show (6*k+3)/6=k by omega] at b c
  exact ⟨b.trans (slots u ⟨k,l⟩).1,c.trans (slots u ⟨k,l⟩).2⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
