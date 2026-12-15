import Rule30.ForwardLoomCapsulePairs

/-! The same western guard rejects three complete replacement tapes,
not only bit errors that would make a raw parse fail. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Beacon (Stable)

variable (n : Nat) (a b : Bool)

theorem wrongLead : refused (pairRow n true false) := by
  have q := Beacon.extend (t:=5) (p:=4) (n:=1) (b:=pin n-41) (z:=0x259fc8727789c989cf08)
    (by decide) (by unfold Beacon.recovers;decide +kernel)
  rw [show pin n-41+↑(41*1:Nat)=pin n by omega] at q
  have e : pairRow n true false=Canal.lay (pin n-41) 5 0x259fc8727789c989cf08 := q.symm
  rw [e]
  have g := Canal.silent (t:=5) (z:=0x259fc8727789c989cf08) (k:=307)
    (by decide +kernel) (pin n-41)
  rintro ⟨i,u⟩
  have r := g (172+13*n) i
  rw [show pin n-41-41*↑(172+13*n:Nat)=0 by unfold pin origin;omega] at r
  exact r ((Canal.atZero _).mp u)

theorem wrongStart : refused (pairRow n false b) := by
  have q := Canal.silent (t:=4) (z:=pair false b) (k:=if b then 35 else 22)
    (by cases b <;> decide +kernel) (pin n)
  rintro ⟨i,u⟩
  have r := q (173+13*n) i
  rw [show pin n-41*↑(173+13*n:Nat)=0 by unfold pin origin;omega] at r
  exact r ((Canal.atZero _).mp u)

theorem genuine : pairRow n true true=run (board n true) 866 := by rw [landed];rfl

theorem unedited (t : Nat) :
    trial n 866 (pairRow n true true) t=run (board n true) t := by
  rw [trial,genuine]
  split
  · rfl
  rw [←run_add,show 866+(t-866)=t by omega]

theorem answer :
    Stable (trial n 866 (pairRow n a b)) ↔ [a,b]≠packet := by
  constructor
  · rintro h e
    obtain ⟨rfl,u⟩ := List.cons.inj e
    obtain ⟨rfl,_⟩ := List.cons.inj u
    have g := h (date n)
    rw [unedited,(report n).actual,(report n).expected] at g
    contradiction
  intro h
  apply continuation n (b:=pin n) (p:=4) (z:=pair a b) (by decide)
    ⟨173+13*n,by unfold pin origin;omega,by omega⟩
  cases a with
  | false => exact wrongStart n b
  | true =>
    cases b with
    | false => exact wrongLead n
    | true => contradiction

theorem full :
    (reader n true).parse (moving (pairRow n a b)) 3 [a,b]=true ∧
    ((∃i w,(reader n true).parse (moving (pairRow n a b)) i (packet++w)=true) ↔
      ¬Stable (trial n 866 (pairRow n a b))) := by
  refine ⟨parses n a b,?_⟩
  rw [answer]
  constructor
  · rintro ⟨i,w,q⟩
    have g := (Flare.Late.unique q (parses n a b)).2
    obtain ⟨rfl,h⟩ := List.cons.inj g
    obtain ⟨rfl,_⟩ := List.cons.inj h
    exact fun f => f rfl
  intro e
  obtain ⟨rfl,h⟩ := List.cons.inj (Classical.byContradiction e)
  obtain ⟨rfl,_⟩ := List.cons.inj h
  exact ⟨3,[],parses n true true⟩

end Rule30.ForwardLoom.Capsule
