import Rule30.CompassBellApertureSevenShoreCode

/-!
The same raw-tape encoding decodes every successive binary
frame. The detector sees every tick of the ordinary physical
orbit. An unbounded sequence of frames survives every mark.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Tag (Bits)
open Well (scanner Fires)

def Ready (w : Bits) :=
  ∃ s d m k,Window s d m ∧ m≤2^k ∧ w=tape s d m k

def states (w : Bits) := iterateSource CTS.next (start w)

variable {w : Bits}

theorem Ready.exact (u : Ready w) : reaches w ↔ detects w := by
  obtain ⟨_,_,_,_,a,b,rfl⟩ := u
  exact a.correct b

theorem Ready.restart (u : Ready w) :
    let s := code.row w
    let y := states w
    ∃ h r : Nat → Nat,h 0=0 ∧ (∀ t v,t<v → r t<r v) ∧
      (∀ t,Ready (y (h t)).tape ∧ y (h t)=start (y (h t)).tape ∧
        code.row (y (h t)).tape=run s t ∧ h t≤r t ∧ r t<h (t+1) ∧
        (query (run s t)=true →
          w.length≤r t ∧ h t+2^t≤r t ∧ h t+(y (h t)).tape.length≤r t ∧
          Fires machine (run s t 3) (y (r t)) ∧
          (y (r t)).phase.val=(run s t 3).toNat) ∧
        ∀ i,h t≤i → i<h (t+1) → ((scanner machine).Mark (y i) ↔
          i=r t ∧ detector.fires (run s t))) ∧
      (∀ i,(scanner machine).Mark (y i) ↔ ∃ t,i=r t ∧ detector.fires (run s t)) := by
  obtain ⟨s,d,m,k,g,p,rfl⟩ := u
  rw [g.encoded,states,start,initial]
  obtain ⟨h,r,v⟩ := g.everyTick p
  refine ⟨h,r,v.1,v.order,?_,v.hits⟩
  intro t
  obtain ⟨a,b⟩ := g.runAll p t
  obtain ⟨l,f,_,q,z⟩ := v.2.2 t
  have e := v.2.1 t
  change iterateSource CTS.next _ _=_ at e
  rw [←initial (run s t)] at e
  refine ⟨?_,?_,?_,l,f,?_,z⟩
  · rw [e];exact ⟨_,_,_,_,a,b,rfl⟩
  · rw [e];rfl
  · rw [e];exact a.encoded _
  intro y
  obtain ⟨u0,u1,u2,u3⟩ := q y
  have x : 2^t≤2^(k+t) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨u0,by omega,u2,u3⟩

theorem Ready.nonempty (u : Ready w) : w≠[] := by
  obtain ⟨s,d,m,k,a,b,rfl⟩ := u
  have q : 2^k≤(tape s d m k).length := Well.initialLength _ _ _ _ _
  intro f
  rw [f,List.length_nil] at q
  have := Nat.two_pow_pos k
  omega

theorem Ready.live (u : Ready w) : ¬ Halts CTS.next CTS.halted (start w) := by
  obtain ⟨h,r,_,_,v,_⟩ := u.restart
  have e (t : Nat) : t≤h t := by
    induction t with
    | zero => omega
    | succ t ih =>
      have q := (v t).2.2.2.1
      have p := (v t).2.2.2.2.1
      exact Nat.lt_of_le_of_lt (Nat.le_trans ih q) p
  have a (n : Nat) (x : Well.Config machine) :
      iterateSource CTS.next x (n+1)=CTS.next (iterateSource CTS.next x n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (CTS.next x)
  rintro ⟨n,z⟩
  have d (k : Nat) : (states w (n+k)).tape=[] := by
    induction k with
    | zero => exact z
    | succ k ih =>
      rw [←Nat.add_assoc]
      unfold states at ih ⊢
      rw [a,CTS.next,ih]
      exact ih
  have q := d (h n-n)
  rw [Nat.add_sub_of_le (e n)] at q
  exact (v n).1.nonempty q

end Rule30.Watched.Control.Seven.Edge.Shore
