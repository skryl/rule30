import Rule30.DrumPitchLogicIntakeReturnOrbit

/-! A 54-block stop card with the last three operations replaced.
The hidden register retains both the data bit and the updated phase.
Whole intervening slots keep both bits while every input pin and every
sampled lamp stays low. The final quiet slot restores a standard door. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def card : Radix.Card := ⟨5,true,2⟩
def launch : Ops := (0::(Radix.ops card).take 50)++[7,15,1]
def waitSlot : Ops := List.replicate 54 2
def deliver : Ops := List.replicate 49 2++[3,2,2,10,17]

def path (live next : Bool) := if live then launch else if next then deliver else waitSlot
def label (live : Bool) (u : Data) := if live then entryState u else fullState u
def visible (live : Bool) (u : Data) := mk (live && front u) (rear u)
def advance (live : Bool) (u : Data) := mk (front u) (xor (rear u) (live && front u))

def high (u : Data) (i : Nat) :=
  ((i==50) && front u) || ((i==3) && front u && !rear u)

def valid (u : Data) (goal : Label) : Nat → Ops → Label → Bool
  | _,[],s => decide (s=goal)
  | i,q::qs,s =>
    let b := link q s
    b.ok && (b.pin==((i==0) && front u)) && (!watch i || (b.lamp==high u i)) &&
      valid u goal (i+1) qs b.next

def Trace (x : Row) (k n : Nat) (u : Data) :=
  ∀i,i<n → Penta.Tern.pin (film x) i=(((k+i)==0) && front u) ∧
    (watch (k+i)=true → Penta.Tern.lamp (film x) i=high u (k+i))

theorem size : ∀a b,(path a b).length=54 := by decide +kernel

theorem verified : ∀a b u,(a && b)=false →
    valid (visible a u) (label b (advance a u)) 0 (path a b) (label a u)=true := by
  decide +kernel

theorem samples : ∀u,∀k : Fin 9,
    high u (6*k.val+2)=Radix.output card u k.val ∧
    high u (6*k.val+3)=Radix.flag card u k.val := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data}

theorem runOps {s t : Label} {qs : Ops} {k : Nat}
    (h : Held x (codes qs++ys) 20 (word s)) (v : valid u t k qs s=true) :
    Held (stepBy x qs.length) ys 20 (word t) ∧ Trace x k qs.length u := by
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
    have a := ih z v.2
    rw [List.length_cons,show qs.length+1=1+qs.length by omega,stepBy_add]
    refine ⟨a.1,?_⟩
    intro i l
    cases i with
    | zero =>
      rw [Penta.Tern.pin,zero,r,Nat.add_zero,←atLamp,zero,w]
      refine ⟨beq_iff_eq.mp v.1.1.2,?_⟩
      intro z
      have e := v.1.2
      rw [z] at e
      simpa using e
    | succ i =>
      have z := a.2 i (by omega)
      rw [place,Penta.Tern.pin,←compose,←atLamp,←compose,show k+1+i=k+(i+1) by omega] at z
      rw [Penta.Tern.pin,←atLamp,show i+1=1+i by omega]
      rw [show k+(1+i)=k+(i+1) by omega]
      exact z

private def key (a : Bool) (u : Data) : Socket.Idx :=
  if a then beginAt u else [17,2,12,7][u.val]!

private theorem first : ∀a b u,
    codes (path a b)=Socket.seq (key a u)++codes ((path a b).drop 1) ∧
    word (label a u)=(Socket.spec (key a u)).input ∧ 30<(Socket.spec (key a u)).n ∧
    (Socket.early (key a u)).testBit 30=rear u := by decide +kernel

/-- The rear phase has its usual physical site even when the
front pin is dark and a second bit is retained internally. -/
theorem phase {a b : Bool}
    (h : Held x (codes (path a b)++ys) 20 (word (label a u))) : film x 2=rear u := by
  obtain ⟨v,w,l,e⟩ := first a b u
  rw [v,List.append_assoc,w] at h
  exact ((Socket.short h) 30 l).symm.trans e

def Display (y : Row) (u : Data) :=
  y (-1)=front u ∧ y 2=rear u ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
    ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output card u k ∧
      Penta.Tern.lamp y (6*k+3)=Radix.flag card u k

theorem runSlot {a b : Bool} (l : (a && b)=false)
    (h : Held x (codes (path a b)++ys) 20 (word (label a u))) :
    Held (stepBy x 54) ys 20 (word (label b (advance a u))) ∧
      Display (film x) (visible a u) := by
  have z := runOps h (verified a b u l)
  rw [size] at z
  have pin := (z.2 0 (by decide)).1
  rw [Penta.Tern.pin,zero] at pin
  have back : ∀c v,rear (visible c v)=rear v := by decide
  refine ⟨z.1,pin,(phase h).trans (back a u).symm,?_,?_⟩
  · intro i hi r
    have e := (z.2 i r).1
    simpa [show (i==0)=false from beq_eq_false_iff_ne.mpr (by omega)] using e
  intro k hk
  have e := samples (visible a u) ⟨k,hk⟩
  have lamp (i : Nat) (small : i<54) (watched : watch i=true) :
      Penta.Tern.lamp (film x) i=high (visible a u) i := by
    simpa only [Nat.zero_add] using (z.2 i small).2 (by rw [Nat.zero_add];exact watched)
  exact ⟨(lamp _ (by omega) (by unfold watch;simp)).trans e.1,
    (lamp _ (by omega) (by unfold watch;simp)).trans e.2⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
