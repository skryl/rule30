import Rule30.LampStopMeterOverflowCheck

/-! The packed certificate traces ordinary Rule 30 cells. The receiver
is still arbitrary. No edits are used unless the diagnostic flag is set. -/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Growth
open Ruler (frame)
open HiddenTile (Strip)
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option Elab.async false

structure Ready (c : Choice) (x : Row) (p w : Nat) : Prop where
  east : East x p
  bits : ∀r<c.ray+1,western x r=w.testBit r

variable {c : Choice} {x : Row} {p w k : Nat}

theorem Ready.run (h : Ready c x p w) (t : Nat) :
    Ready c (frame x t) (p+t) (Choice.evolve p w t) := by
  induction t with
  | zero => rwa [Ruler.origin,Nat.add_zero,Choice.evolve]
  | succ t ih =>
    refine ⟨h.east.stays _,?_⟩
    rw [western_next,ih.east.input,Choice.evolve,←Repeat.next_ok]
    exact fillLocal ih.bits _

theorem Ready.pair (h : Ready c x p w) : Strip x (-↑c.ray) 2 (c.pair w) := by
  intro i l
  have a := c.size
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero,←show western x c.ray=x (-↑c.ray) from rfl,
      h.bits _ (by omega), Choice.pair]
    exact (by decide : ∀b d : Bool,b=(b.toNat+2*d.toNat).testBit 0) _ _
  rw [show -↑c.ray+↑(1:Nat)= -(↑(c.ray-1:Nat):Int) by omega,
    ←show western x (c.ray-1)=x (-↑(c.ray-1:Nat)) from rfl,h.bits _ (by omega),Choice.pair]
  exact (by decide : ∀b d : Bool,d=(b.toNat+2*d.toNat).testBit 1) _ _

def Controlled (c : Choice) (x : Row) (k : Nat) := Ready c x 0 (c.startWord k)

theorem Controlled.aligned (h : Controlled c x k) : Aligned x false k := by
  refine ⟨h.east,?_⟩
  intro r l
  have a := c.size
  rw [h.bits r (by omega),Choice.startWord,Nat.testBit_or,Nat.testBit_shiftLeft,
    decide_eq_false (by omega : ¬38≤r),Bool.false_and,Bool.or_false]
  rfl

def changed (x : Row) (e : Bool) : Row := fun z =>
  if z = -37 then x z ^^ e else x z

def result (k : Nat) (e : Bool) := (k+1) ^^^ (if e then 4 else 0)

theorem changed_write (h : Shows x (k+1)) (e : Bool) :
    changed x e=write x (result k e) := by
  funext i
  obtain ⟨f,_,g,_,z⟩ := h
  unfold changed write result
  simp only [Nat.testBit_xor]
  by_cases u : i = -33
  · subst i;cases e <;> simp [f]
  by_cases v : i = -35
  · subst i;cases e <;> simp [g,show (4:Nat).testBit 1=false by decide]
  rw [if_neg u,if_neg v]
  split
  · rename_i r;subst i;rw [z];cases e <;> rfl
  rfl

theorem Controlled.restart (h : Controlled c x k) (e : Bool) :
    Aligned (changed (frame x 5) e) true (result k e) := by
  rw [changed_write h.aligned.finish.showing]
  exact h.aligned.finish.edit _

theorem Controlled.enter (h : Controlled c x k) (t : Nat) :
    Ready c (frame x t) t (c.ingress k t) := by
  simpa only [Nat.zero_add] using (Ready.run h t)

theorem Controlled.resume (h : Controlled c x k) (e : Bool) :
    Ready c (changed (frame x 5) e) 5 (c.exitWord k e) := by
  refine ⟨(h.restart e).east,?_⟩
  intro r l
  rw [Choice.exitWord,Nat.testBit_xor,←(h.enter 5).bits _ l,western,western,changed]
  by_cases j : r=37
  · subst r;rw [if_pos (by decide)];cases e <;> rfl
  rw [if_neg (by omega)]
  cases e
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow]
  simp [j,Ne.symm j]

theorem Controlled.before (h : Controlled c x k) (i : Nat) (l : i<5) :
    Strip (frame x i) (-↑c.ray) 2 (c.pilot i) := by
  rw [←(c.check k false).1 i l]
  exact (h.enter i).pair

theorem Controlled.after (h : Controlled c x k) (e : Bool) (i : Nat) (l : i<c.ticks-5) :
    Strip (frame (changed (frame x 5) e) i) (-↑c.ray) 2 (c.pilot (5+i)) := by
  rw [←(c.check k e).2.1 i l]
  exact ((h.resume e).run i).pair

theorem Controlled.signal (h : Controlled c x k) (e : Bool) :
    frame (changed (frame x 5) e) (c.ticks-5) (-↑c.ray)=(c.bit k ^^ e ^^ c.accept) := by
  have v := ((h.resume e).run (c.ticks-5)).bits c.ray (by omega)
  exact v.trans (c.check k e).2.2

end Rule30.Grid.Revisit.Visit.Three.Overflow
