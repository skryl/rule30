import Rule30.WatchHeadLiftGrowth
import Rule30.WatchHeadLiftControlCert

/-!
A one-cell control diagnostic. Restore just the selected cell, at
the instant it has been written, to its regular value. At unboundedly
many writes this makes the next contact happen strictly earlier.
-/
namespace Rule30.HeadLift
open Packet Ruler
open HeadFuse (Pair)

/-- Copy for diagnosis only. -/
def restore (b : Pair) (n t : Nat) (z : Bool) : Row :=
  fun j => if j=address n z then value (state (n+1)+t) z else frame (input b) (t+1) j

def Controls (b : Pair) (n t : Nat) (z : Bool) (d : Nat) :=
  Tap b n t z ∧
  Quiet (input b) (cut (n+2)) (state (n+2)) (t+d+1) ∧
  Onset (restore b n t z) (cut (n+2)) (state (n+2)+(t+1)) (d-1)

namespace Wave

variable {b : Pair} {n t i m : Nat} {z : Bool}

theorem ranked (h : i<4368) :
    rank i≤312 ∧ ∀ c : Fin 4,rank (link i c.val)<rank i ∨ witness (link i c.val)=true := by
  have e := controlChecked ⟨i,h⟩
  rwa [works,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e

theorem countDown (h : i<4368) (e : Edge i m) : rank m<rank i ∨ witness m=true := by
  obtain ⟨c,rfl⟩ := e
  exact (ranked h).2 c

theorem specs (h : witness i=true) :
    (age i=0 ∧ 2+2*delay i≤width i ∧ 30<width i) ∧
    ∀ k : Fin (delay i),fits (phase i+k.val+1) (evolve (cells i) (k.val+1))=true ∧
    fits (phase i+k.val+1) (evolve (revised i) k.val)=decide (k.val+1<delay i) := by
  rwa [witness,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h

theorem Pulse.soon {b : Pair} {n t i : Nat} (h : Pulse b n t i) :
    ∃ a u z j,n≤a ∧ t<u ∧ u≤t+rank i+1 ∧ Tap b a u z ∧
      Pulse b (a+1) u j ∧ witness j=true := by
  rcases h.linkedTick with ⟨m,p,e,_,v,_⟩|⟨z,m,f,p,e,_⟩
  · have drop := (countDown h.2.1 e).resolve_right (fun g => by
      have w := (specs g).1.1
      omega)
    obtain ⟨a,u,z,j,l,r,w,q,d,g⟩ := p.soon
    exact ⟨_,_,_,_,l,by omega,by omega,q,d,g⟩
  rcases countDown h.2.1 e with drop|done
  · obtain ⟨a,u,v,j,l,r,w,q,d,g⟩ := p.soon
    exact ⟨_,_,_,_,by omega,by omega,by omega,q,d,g⟩
  exact ⟨_,_,_,_,by omega,by omega,by omega,f,p,done⟩
termination_by rank i
decreasing_by all_goals exact drop

theorem addressBit (n : Nat) (z : Bool) :
    cut (n+2)+↑(atBit z)=address n z := by
  cases z <;> simp [address,atBit,cut] <;> omega

theorem Pulse.selector (h : Pulse b (n+1) t i) (e : Tap b n t z) (q : witness i=true) :
    testBit i=z := by
  have s := h.2.2.1
  have v := h.2.2.2.2 30 (specs q).1.2.2
  rw [show cut (n+1+1)+↑(30:Nat)=cut (n+1) by unfold cut;omega] at v
  rw [testBit,v,beat,show (phase i+1)%15=(state (n+1)+t)%15 by unfold state at *;omega]
  exact e.2.2.1

theorem Pulse.restoreAt (h : Pulse b (n+1) t i) (e : Tap b n t z)
    (q : witness i=true) :
    Has (restore b n t z) (cut (n+2)) (width i-2) (revised i) := by
  have w := (specs q).1.2.2
  have a := Quad.Glider.after h.2.2.2.2 1 (m:=width i-2) (by omega)
  rw [←add] at a
  intro k l
  rw [revised,h.selector e q,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_two_pow,
    a _ l,restore,←addressBit]
  by_cases u : atBit z=k
  · subst k
    rw [addressBit,e.pair.1]
    simp
  simp [u,show cut (n+2)+↑k≠cut (n+2)+↑(atBit z) by omega]

theorem Pulse.sensitive (h : Pulse b (n+1) t i) (e : Tap b n t z)
    (q : witness i=true) : Controls b n t z (delay i) := by
  have u := specs q
  have d : 0<delay i := by unfold delay;split <;> decide
  have s : phase i=(state (n+2)+t)%15 := h.2.2.1
  have w := u.1.2.1
  have alt (k : Nat) (l : k<delay i) :
      Rail (frame (restore b n t z) k) (cut (n+2)) (state (n+2)+(t+1)+k) ↔ k+1<delay i := by
    have v := Quad.Glider.after (h.restoreAt e q) k (m:=2) (by omega)
    have a := (u.2 ⟨k,l⟩).2
    dsimp only at a
    rw [←fitEq v (Nat.le_refl _) (s:=phase i+k+1) (by omega),a,decide_eq_true_eq]
  refine ⟨e,?_,?_,?_⟩
  · intro r l
    by_cases y : r<t+1
    · exact h.2.2.2.1 r y
    let k := r-(t+1)
    have m : k<delay i := by unfold k;omega
    have v := Quad.Glider.after h.2.2.2.2 (k+1) (m:=2) (by omega)
    rw [←add,show t+(k+1)=r by unfold k;omega] at v
    exact (fitEq v (Nat.le_refl _) (s:=phase i+k+1) (by unfold k;omega)).mp (u.2 ⟨k,m⟩).1
  · intro r l
    exact (alt r (by omega)).mpr (by omega)
  rw [alt _ (by omega)]
  omega

end Wave

/-- From every time after handoff, another selected write with an
essential effect on the next arrival occurs in at most 313 ticks.
The alternative is for diagnosis only. -/
theorem control (b : Pair) (h : b.high=true) (t : Nat) (l : 95≤t) :
    ∃ a u z d r v,t<u ∧ u≤t+313 ∧ (d=21 ∨ d=24) ∧
      Controls b a u z d ∧ u+d<r ∧ r≤u+29 ∧ Tap b (a+1) r v := by
  obtain ⟨n,i,_,p⟩ := (issued b h).later (t-95)
  rw [show 95+(t-95)=t by omega] at p
  obtain ⟨a,u,z,j,_,g,s,e,y,q⟩ := p.soon
  have r0 := (Wave.ranked p.2.1).1
  have c := y.sensitive e q
  obtain ⟨r,v,k,_,m,f,_⟩ := e.next y
  have d : ¬r<u+Wave.delay j+1 := fun x => f.1.2 (c.2.1 r x)
  refine ⟨a,u,z,Wave.delay j,r,v,g,by omega,?_,c,by omega,m,f⟩
  unfold Wave.delay
  split <;> omega

end Rule30.HeadLift
