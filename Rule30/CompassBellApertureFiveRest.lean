import Rule30.CompassBellApertureFiveView

/-!
Twelve-cell crossings can be used as a delay preserving all five
states. A group of eight returns the low 112 bits to the entry word.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Store FeedRail

def strip (d : Nat) : Program :=
  .push (12*d) (Twelve.pack d 0) :: triples (10*d)

theorem passes (r x : Nat) :
    width (triples r)=0 ∧ time (triples r)=3*r ∧
    legal (triples r) x=Twelve.safe r x ∧ result (triples r) x=Twelve.go r x := by
  induction r generalizing x with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨p,q,e,f⟩ := ih (Control.act 2 x)
    rw [show triples (r+1)=[.pulse false,.pulse true,.pulse true]++triples r by
      rw [triples,List.replicate_succ,List.flatten_cons];rfl,Twelve.go_next]
    change 0+(0+(0+width (triples r)))=0 ∧
      1+(1+(1+time (triples r)))=3*(r+1) ∧
      ((!x.testBit 0) && (true && (true && legal (triples r) (Control.act 2 x))))=
        Twelve.safe (r+1) x ∧ result (triples r) (Control.act 2 x)=Twelve.go r (Control.act 2 x)
    rw [p,q,e,f,Twelve.safe,Twelve.safe,Twelve.commands,Twelve.commands,List.replicate_succ,Replay.legal]
    simp [Twelve.commands];omega

theorem size (d : Nat) : width (strip d)=12*d ∧ time (strip d)=30*d := by
  obtain ⟨p,q,_⟩ := passes (10*d) 0
  rw [strip,width,time,p,q,Op.width,Op.time]
  omega

theorem packed (d x : Nat) : prepend (12*d) (Twelve.pack d 0) x=Twelve.pack d x := by
  have e : Twelve.pack d x=Twelve.pack d 0 + 2^(12*d)*x := by
    induction d with
    | zero => simp [Twelve.pack]
    | succ d ih =>
      rw [Twelve.pack,Twelve.pack,Twelve.block,Twelve.block,ih,Nat.mul_succ,
        Nat.pow_add,Nat.mul_add,Nat.mul_comm _ (2^12),Nat.mul_assoc 4096]
      omega
  have lt : Twelve.pack d 0 < 2^(12*d) := by
    clear e
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Twelve.pack,Twelve.block,Nat.mul_succ,Nat.pow_add]
      omega
  rw [prepend,Nat.mod_eq_of_lt lt,e]

theorem effect {x : Nat} (h : x.testBit 0=true) (d : Nat) :
    legal (strip d) x=true ∧ result (strip d) x=Twelve.after x d := by
  obtain ⟨a,b⟩ := Twelve.drain h d 0
  rw [Nat.zero_add] at a b
  rw [strip,legal,Op.ok,Op.update,packed,(passes _ _).2.2.1,a,result,Op.update,
    packed,(passes _ _).2.2.2,b]
  exact ⟨rfl,rfl⟩

theorem start_strip (d x : Nat) (p : Rail) :
    start (strip d) p x=build (Motion.compile (triples (10*d)) p) (Twelve.pack d x) := by
  rw [start,(size _).1,strip,Motion.compile,Op.rail]
  apply FeedRail.place
  · rw [←packed];exact bottom _ _ _
  exact Twelve.extract _ _

private def orbit (j : Nat) : Nat :=
  [0x72df0265d8d07c792c0480073757,0xab6772d7226de9366eb3397c353f,
   0x886d8a1b77923cd490fc80073757,0x93196424cd34c28d779b397c353f,
   0x48b227e4a24332ffac0480073757,0xb8099b829a7b87926eb3397c353f,
   0xd0dc6ec00797fb4890fc80073757,0x2923c5f6fdf58ba0779b397c353f][j%8]!

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 12000 in
private theorem tested : ∀ j : Fin 8,
    check 3 112 (· == orbit (j.val+1)) (strip 1) ⟨112,[orbit j.val]⟩=true := by
  decide +kernel

private theorem next_word {x j : Nat} (h : x%2^112=orbit j) :
    Twelve.move x%2^112=orbit (j+1) := by
  have a := tested ⟨j%8,by omega⟩
  change check 3 112 (· == orbit (j%8+1)) (strip 1) ⟨112,[orbit (j%8)]⟩=true at a
  have b : orbit (j%8)=orbit j := by simp [orbit]
  have c : orbit (j%8+1)=orbit (j+1) := by
    rw [orbit,orbit,show (j%8+1)%8=(j+1)%8 by omega]
  rw [b,c] at a
  have u := beq_iff_eq.mp (sound (x:=x) (p:=⟨112,[orbit j]⟩)
    (List.mem_singleton.mpr h) a).2
  have e : ∀ k : Fin 8, (orbit k.val).testBit 0=true := by decide +kernel
  have v := e ⟨j%8,by omega⟩
  change (orbit (j%8)).testBit 0=true at v
  rw [b,←Match.same h 0 (by decide)] at v
  rw [(effect v 1).2] at u
  exact u

private theorem orbit_return {x j : Nat} (h : x%2^112=orbit j) (d : Nat) :
    Twelve.after x d%2^112=orbit (j+d) := by
  induction d generalizing j x with
  | zero => exact h
  | succ d ih =>
    rw [show j+(d+1)=j+1+d by omega]
    exact ih (next_word h)

theorem rest {x : Nat} {i : State} (h : Holds x i) (k : Nat) :
    legal (strip (8*k)) x=true ∧ Holds (result (strip (8*k)) x) i := by
  have e : ∀ j : State, (word j).testBit 0=true ∧ word j=orbit ([0,1,4,5,6][j.val]!) := by
    decide +kernel
  have a := (e i).1
  rw [←Match.same h 0 (by decide)] at a
  obtain ⟨b,c⟩ := effect a (8*k)
  rw [c,Holds]
  refine ⟨b,?_⟩
  unfold Holds at h
  rw [(e i).2] at h ⊢
  rw [orbit_return h,orbit,orbit,show ∀ j : Nat, (j+8*k)%8=j%8 by intros;omega]

end Rule30.Watched.Control.Motion.Quint.Space
