import Rule30.WatchHeadCanalPrimeWireHistory

/-! A one-bit delivery to the final stationary receiver. It is the
first nonidle phase-four observation, even though it still passes
the gate. There is no receiver clock reset in these histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
open Watched.Control.Seven.Edge Packet

variable {x : Row} {b : Int} {t : Nat}

theorem atRest (h : Lower x (b+41) 3) : packet b x=idle := by
  rw [packet,show b+4=b+41-↑(37:Nat) by omega,h,show b+5=b+41-↑(36:Nat) by omega,h,
    show b+6=b+41-↑(35:Nat) by omega,h,show b+7=b+41-↑(34:Nat) by omega,h,
    show b+8=b+41-↑(33:Nat) by omega,h]
  decide +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem entering (h : Pulse x b) (l : t<109) (p : t%13=5) :
    packet (b-41) (run x t)=idle := by
  have c : ∀i : Fin 109,i.val%13=5 →
      ((start::crossing)[i.val]?).any (fun e => decide (8≤e.fixed) && e.bits%2^8==0x7b)=true :=
    by decide +kernel
  exact readAt (sample (w:=0x7b) (m:=8) h (by omega) (c ⟨t,l⟩ p)) (by decide)

theorem precedes {k s : Nat} (a : trace x b s k) (p : Pulse (run x k) b) (j : Nat)
    (l : t<test k j) (e : (s+j+1+t)%13=4) :
    packet (receiver b j) (run x t)=idle := by
  have g := deliver a p j
  let m := k+129*j
  have r (i : Nat) (w : i≤m) : Lower (run x i) (b-41*↑j) (s+j+i) := by
    induction i with
    | zero =>
      rw [Nat.add_zero]
      have v : Lower x b s := by
        by_cases z : k=0
        · subst k;simpa using a.2
        simpa using (a.1 0 (by omega)).1
      exact Fork.westward v j
    | succ i ih => exact (ih (by omega)).next (g.1.2 _ w)
  by_cases y : t≤m
  · apply atRest
    rw [show receiver b j+41=b-41*↑j by unfold receiver;omega]
    exact (r _ y).phase (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (show ¬t<m by omega))
  have u : (s+j+m)%13=11 := by
    have w := r _ (Nat.le_refl m)
    have d : ∀i : Fin 13,ground i.val 0=ground 11 0 → ground i.val 1=ground 11 1 →
        ground i.val 2=ground 11 2 → ground i.val 3=ground 11 3 →
        ground i.val 4=ground 11 4 → ground i.val 5=ground 11 5 → i.val=11 := by decide +kernel
    have eq (u : Nat) : ground ((s+j+m)%13) u=ground 11 u := by
      have v := w.phase (u:=(s+j+m)%13) (by omega)
      exact (v _).symm.trans (g.2.1 _)
    exact d ⟨_,Nat.mod_lt _ (by decide)⟩ (eq 0) (eq 1) (eq 2) (eq 3) (eq 4) (eq 5)
  rw [run_add]
  exact entering g.2 (by unfold m test at *;omega) (by omega)

variable (n : Nat) (w : Chime.Input)

theorem unique (d : 0<n) (l : t<time n ∨ w≠Chime.key) (e : (t+n)%13=4) :
    packet 0 (Chime.history n w t)=idle := by
  by_cases z : w=Chime.key
  · rw [z,Chime.ordinaryRoute]
    have lt := l.resolve_right (fun f => f z)
    have a := precedes (Chime.packet n).1 (Chime.packet n).2 (n-1) (t:=t)
      (by unfold time test at *;omega) (by omega)
    rwa [show receiver (site n) (n-1)=0 by unfold receiver site;omega] at a
  have p := Fork.westward (stayed n w z t) (n-1)
  rw [show site n-41*↑(n-1:Nat)=0+41 by unfold site;omega] at p
  exact atRest (p.phase (by omega))

theorem result (d : 0<n) :
    let y := receive n w
    (∀i<time n,(i+n)%13=4 → packet 0 (Chime.history n w i)=idle) ∧
    packet 0 y=(if w=Chime.key then prime else idle) ∧
    accepts (packet 0 y)=true ∧ (y 6=false ↔ w=Chime.key) ∧
    forced n w (y 6)=Chime.history n w ∧
    regular n (forced n w true) ∧ Broken n (forced n w false) (time n+21) := by
  refine ⟨fun _ l => unique n w d (Or.inl l),signal n w d,(readout n w).1,
    (readout n w).2,natural n w,silent n w,?_⟩
  simpa only [arrival,wait,if_neg (by omega : n≠0),Nat.add_assoc] using trigger n w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
