import Rule30.DoubleRelayAltPhase

/-!
Every legal non-comparison stage occurs exactly at its prescribed
remaining physical height. In particular each amount 1 through D
reaches the same shared DECJZ X instruction.
-/
namespace Rule30.Two.RelayAlt
open Recurrent
open Choice (board center)
open Choice.Index (tag)
open Ferry (Valid)
open RelayTrack (Matches)
open Loop (up gap slots span base upper low inverse config)

def phase (x y k : Nat) := Stage.decode (Ferry.job (up x y) (up y x) k)

theorem physical (x y k : Nat) (l : k≤slots x y) :
    Stage.Legal (gap x y) (phase x y k) ∧
    (phase x y k).raw (gap x y)=Ferry.job (up x y) (up y x) k := by
  induction k with
  | zero =>
    have e : phase x y 0=Stage.pair x y := by
      simp [phase,Ferry.job,Stage.decode,inverse]
    rw [e];exact ⟨rfl,by simp [Ferry.job,Stage.raw]⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have v := (Ferry.compiled (up x y) (up y x) false).path k (by unfold slots at l;omega)
    have h := v.1.exactSize
    rw [← q,Stage.raw_size] at h
    have z : 0<(phase x y k).left := by unfold slots at l;omega
    have u := p.step z
    rw [phase,Ferry.job_step _ _ _ (by unfold slots at l;omega),← q,Stage.raw_next p z,
      Stage.recover u]
    exact ⟨u,rfl⟩

def pointer (x y : Nat) (g : Bool) : Nat → Bool
  | 0 => g
  | k+1 => (phase x y k).pick (pointer x y g k)

theorem atPass (x y : Nat) (g : Bool) (k : Nat) (h : k≤slots x y) :
    ∃ r, Ready r (slots x y-k) (gap x y) (phase x y k) (pointer x y g k) (padding x y) ∧
      Valid (up x y+up y x) k ((phase x y k).raw (gap x y)) ∧
      (phase x y k).final (pointer x y g k)=result x y g ∧
      run (install x y g) (1040*k)=board r (slots x y-k) (padding x y) := by
  have valid : Valid (up x y+up y x) k ((phase x y k).raw (gap x y)) := by
    rw [(physical x y k h).2];exact Ferry.valid _ _ _ h
  induction k with
  | zero =>
    have e : phase x y 0=Stage.pair x y := by simp [phase,Ferry.job,Stage.decode,inverse]
    rw [e] at valid ⊢
    exact ⟨_,⟨rfl,RelayTrack.compiled Stage.mask (up x y) (up y x) g⟩,valid,rfl,rfl⟩
  | succ k ih =>
    have u := physical x y k (by omega)
    obtain ⟨r,v,_,w,t⟩ := ih (by omega) (by rw [u.2];exact Ferry.valid _ _ _ (by unfold slots at h;omega))
    rw [show slots x y-k=(slots x y-(k+1))+1 by omega] at v t
    have l : 0<(phase x y k).left := by rw [← v.size];omega
    have e : phase x y (k+1)=(phase x y k).next := by
      rw [phase,Ferry.job_step _ _ _ (by unfold slots at h;omega),← u.2,Stage.raw_next v.valid l,
        Stage.recover (v.valid.step l)]
    rw [e] at valid ⊢
    rw [pointer,Nat.mul_succ,run_add,t,Choice.turn,Stage.final_next _ _ l]
    exact ⟨_,v.next,valid,w,rfl⟩

theorem exact (x y : Nat) (g : Bool) {t b : Nat} (ht : t≤1040*slots x y+8)
    (hb : tag (extent x y)+t≤b) :
    current (run (encoding.row (Feedback.input x y g)) t) b=
      (phase x y (t/1040)).checkpoint (pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤slots x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨r,v,w,_,h⟩ := atPass x y g k p
  have a : Matches Stage.mask (up x y) (up y x) g (1040*k+u) (run (install x y g) t) := by
    rw [← eq];exact fun _ _ => rfl
  rw [launch,observed a l (by omega) (by omega)]
  have e : run (install x y g) t=run (board r (slots x y-k) (padding x y)) u := by
    rw [eq,run_add,h]
  rw [e]
  exact v.located w u (by omega)

def pass (x y : Nat) (a : Stage) := slots x y-a.left

variable {x y b : Nat} {a : Stage}

theorem found (p : Stage.Legal (gap x y) a) (q : ∀ i j, a≠.pair i j) :
    min x y<pass x y a ∧ slots x y-pass x y a=a.left ∧ phase x y (pass x y a)=a := by
  have s : slots x y=min x y+span (gap x y) := upper _ _
  have e := Stage.short p q
  have k : min x y<pass x y a := by unfold pass;omega
  have l : slots x y-pass x y a=a.left := by unfold pass;omega
  refine ⟨k,l,?_⟩
  rw [phase,Ferry.job,low,if_neg (by omega)]
  change Stage.decode (Ferry.Job.send (slots x y-pass x y a) (pass x y a-min x y))=_
  rw [l,show pass x y a-min x y=span (gap x y)-a.left by unfold pass;omega]
  have t : Ferry.Job.send a.left (span (gap x y)-a.left)=a.raw (gap x y) := by
    cases a <;> first | rfl | exact False.elim (q _ _ rfl)
  rw [t,Stage.recover p]

def Later (a : Stage) := ∀ i j, a≠.pair i j

theorem Later.side (p : Later a) (u : Bool) : a.side u=u := by
  cases a <;> first | rfl | exact False.elim (p _ _ rfl)

theorem Later.raw (p : Later a) (d : Nat) :
    a.raw d=Ferry.Job.send a.left (span d-a.left) := by
  cases a <;> first | rfl | exact False.elim (p _ _ rfl)

theorem Later.recover (p : Later a) (u s : Bool) (h : a.final u=s) :
    u=(s ^^ odd a.turns) := by
  rw [← h,Stage.final,p.side]
  cases u <;> cases odd a.turns <;> rfl

theorem arrive (p : Stage.Legal (gap x y) a) (q : Later a) (g : Bool) :
    ∃ r, Ready r a.left (gap x y) a (result x y g ^^ odd a.turns) (padding x y) ∧
      Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) ∧
      run (install x y g) (1040*pass x y a)=board r a.left (padding x y) := by
  obtain ⟨_,u,e⟩ := found p q
  have w := atPass x y g (pass x y a) (by unfold pass;omega)
  rw [u,e] at w
  obtain ⟨r,v,t,l,k⟩ := w
  rw [q.recover _ _ l] at v
  exact ⟨r,v,t,k⟩

end Rule30.Two.RelayAlt
