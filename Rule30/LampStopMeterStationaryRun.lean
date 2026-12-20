import Rule30.LampStopMeterStationaryRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
A release at slot m starts a true carry at digit m. Earlier slots
toward zero process that carry from m down to zero. Each sum adds
a signed pulse correction to a positive background cost, so a minus
instruction is an advance even at an empty logical count. There is
no saturation or underflow test here.
-/

namespace Field.Machine.Finite.Beacon.Station
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def Digit.process (d : Digit) (r : Registers) : Registers :=
  ⟨d.next r.data,r.pulses+d.toll r.data⟩

def traverse (p : Program) : Nat → Registers → Registers
  | 0,r => r
  | k+1,r => traverse p k ((p k).process ⟨r.data,r.pulses+3⟩)

def result (p : Program) (m : Nat) := traverse p m ((p m).process ⟨true,0⟩)

variable {p : Program} {q : Bits} {d n k : Nat} {r : Registers}

theorem process (h : n+edge k+800=d) (a : 2≤n)
    (l : Running (line (board p q) d) n r.pulses r.data) :
    let y := (p k).process r
    Running (line (board p q) d) (n+800) y.pulses y.data := by
  have f := elapsed (Field.execute r.data (p k).a (p k).b (p k).op) a l (strip h)
  rw [(shape _ _ _).2] at f
  exact f

theorem visit (h : n+edge k=d) (a : 2≤n)
    (l : Running (line (board p q) d) n r.pulses r.data)
    (b : ∀i<k,q i=false) :
    let y := traverse p k r
    Running (line (board p q) d) (n+856*k) y.pulses y.data := by
  induction k generalizing r n with
  | zero => exact l
  | succ k ih =>
    have g := elapsed (Finite.idle r.data) a l
      (standby (by unfold edge at *;omega) (b k (by omega)))
    rw [show width Select.finish=56 by rfl] at g
    have m := process (r:=⟨r.data,r.pulses+3⟩) (k:=k)
      (by unfold edge at *;omega) (by omega) g
    rw [show n+856*(k+1)=n+56+800+856*k by omega]
    exact ih (by unfold edge at *;omega) (by omega) m (fun i hi => b i (by omega))

theorem release (p : Program) (a : Asked q k) (limit : Nat) :
    ∃n : Nat,limit≤n ∧ 2≤n ∧
      Running (line (board p q) (n+20)) n (result p k).pulses (result p k).data := by
  let N := limit+2+856*(k+1)
  have e : limit+2+edge k+856=N+20 := by unfold N edge;omega
  have h := start (p:=p) e a.1
  have g := process (r:=⟨true,0⟩) (k:=k) (by omega) (by omega) h
  have v := visit (k:=k) (r:=(p k).process ⟨true,0⟩) (by omega) (by omega) g a.2
  refine ⟨N,by unfold N;omega,by unfold N;omega,?_⟩
  rw [show limit+2+56+800+856*k=N by unfold N;omega] at v
  exact v

theorem report (p : Program) (a : Asked q k) :
    let y := result p k
    First (board p q) (due 5 y.pulses y.data-7) y.data := by
  exact recognize (fun j e => if_pos e) (release p a)

theorem lower (p : Program) (k : Nat) (r : Registers) :
    r.pulses+3*k≤(traverse p k r).pulses := by
  induction k generalizing r with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [traverse]
    have e := ih ((p k).process ⟨r.data,r.pulses+3⟩)
    simp only [Digit.process] at *
    omega

theorem inactive (p : Program) (a : ∀i,q i=false) (u : Nat) (c : Bool) :
    ¬Signal (board p q) u c := by
  apply silence _ u c
  intro v
  let s : Bits := fun i => decide (i=v)
  have e : Asked s v := ⟨by simp [s],fun i l => decide_eq_false (by omega)⟩
  refine ⟨_,_,_,?_,?_,report p e⟩
  · intro j l
    rw [board,board]
    split
    · rfl
    · dsimp only
      unfold s
      rw [a,decide_eq_false (by omega : (j-21).toNat/856≠v)]
  · have h := lower p v ((p v).process ⟨true,0⟩)
    unfold result due
    omega

theorem alarm (p : Program) (q : Bits) :
    (∃ t c,Signal (board p q) t c) ↔ ∃k,q k=true := by
  constructor
  · rintro ⟨t,c,h⟩
    by_cases e : ∃k,q k=true
    · exact e
    exact (inactive p (q:=q) (fun i => by
      cases f : q i with
      | false => rfl
      | true => exact (e ⟨i,f⟩).elim) t c h).elim
  · rintro ⟨k,h⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases g : ∃i,i<k ∧ q i=true
      · obtain ⟨i,l,b⟩ := g
        exact ih i l b
      refine ⟨_,_,(report p (q:=q) (k:=k) ⟨h,?_⟩).1⟩
      intro i l
      cases b : q i with
      | false => rfl
      | true => exact (g ⟨i,l,b⟩).elim

end Field.Machine.Finite.Beacon.Station
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
