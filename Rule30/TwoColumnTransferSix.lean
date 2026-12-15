import Rule30.TwoColumnTransferSlow

/-! Six labels leave only one possible form of long first halt.
There must be two oppositely directed unit transfers. -/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

theorem unique (a : First.atStep p s h) (v : covers s b) (u : Blind.deadline m b≤h)
    (e : m+1≤6) : single p := by
  intro q i r j d y f z
  by_cases l : q=r
  · exact l
  obtain ⟨x,w,g,c⟩ := Blind.liveY a v u
  obtain ⟨t,n,o,t0,_,t1⟩ := Blind.liveX a v u
  obtain ⟨b',k0,k1,b0,_,b1⟩ := Blind.liveX (Height.mirror a) ⟨v.2,v.1⟩ u
  have b2 : p b'=.decY k0 k1 := by
    cases g : p b' <;> simp [swapped,g] at b0 <;> simp [b0]
  have h0 : 0<h := by
    have e := Nat.mul_pos (show 0<m+1 by omega) (show 0<Blind.rangeX m b+(m+1)+1 by omega)
    unfold Blind.deadline Blind.stages at u
    omega
  let s0 := stateAt p s (h-1)
  let j0 := (step p s0).pc
  have r0 : p j0=.halt := by
    change p (step p (stateAt p s (h-1))).pc=.halt
    rw [←Height.last,Nat.sub_add_cancel h0]
    exact a.1
  have w0 : p s0.pc≠.halt := a.2 _ (by omega : h-1<h)
  let qs := [q,r,x,t,b']
  have nodup : qs.Nodup := by
    have h1 : ([r,x,t,b'].map p).Nodup := by simp [g,t0,b2,f]
    have h2 := List.Pairwise.of_map p (fun _ _ a b => a (congrArg p b)) h1
    have h3 : q≠x := fun e => by rw [e,g] at d;contradiction
    have h4 : q≠t := fun e => by rw [e,t0] at d;contradiction
    have h5 : q≠b' := fun e => by rw [e,b2] at d;contradiction
    exact List.nodup_cons.mpr ⟨by simp [l,h3,h4,h5],h2⟩
  have live (k : Label m) (l : k∈qs) : Blind.live p k := by
    have q0 : Blind.live p q := ⟨by simp [d],fun _ h => by simp [stopped,step,h,d,y]⟩
    have r1 : Blind.live p r := ⟨by simp [f],fun _ h => by simp [stopped,step,h,f,z]⟩
    simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl
    · exact q0
    · exact r1
    · exact c
    · exact t1
    exact Blind.from_swap b1
  have u0 : (j0::s0.pc::qs).Nodup := by
    have n0 : j0≠s0.pc := fun e => w0 (e ▸ r0)
    have n1 : j0∉qs := fun h => (live j0 h).1 r0
    have n2 : s0.pc∉qs := fun h => (live s0.pc h).2 s0 rfl r0
    simp only [List.nodup_cons,List.mem_cons,not_or,n0,n1,n2,nodup,not_false_eq_true,and_self]
  have k := Pool.length_le (t:=Paths.labels m) u0 (fun _ _ => Pool.label_mem _)
  simp only [qs,List.length_cons,List.length_nil,Paths.labels,List.length_ofFn] at k
  omega

def cutoff (m b : Nat) := max (Blind.deadline m b) (Height.deadline m (b*2+25))

theorem six (a : First.atStep p s h) (v : covers s b) (u : cutoff m b≤h) (e : m+1≤6) :
    pair p ∧ ∃ q r, Rate p q 1 ∧ Rate (swapped p) r 1 := by
  unfold cutoff at u
  have g : pair p := ⟨unique a v (by omega) e,
    unique (Height.mirror a) ⟨v.2,v.1⟩ (by omega) e⟩
  exact ⟨g,fast a v g (by omega)⟩

end Rule30.Two.Column.Path.Transfer
