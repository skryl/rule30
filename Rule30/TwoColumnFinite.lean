import Rule30.TwoColumnMachine

/-!
An existential finite input for the stationary simulation. Even the
same finite word length works for all tables and all starting pairs
in a given square. The proof chooses a last occupied depth using
finiteness, without a computable bound on that depth.
-/
namespace Rule30.Two.Column.Path
open Reach Ray
open First.Resident (enabled)
variable {m : Nat}

private theorem common (n : Nat) {P : Nat → Nat → Prop}
    (v : ∀ x<n, ∃ k, ∀ h, k≤h → P x h) :
    ∃ k, ∀ x<n, ∀ h, k≤h → P x h := by
  induction n with
  | zero => exact ⟨0,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨j,g⟩ := ih (fun x l => v x (by omega))
    obtain ⟨k,u⟩ := v n (by omega)
    refine ⟨j+k,fun x l h e => ?_⟩
    by_cases a : x=n
    · subst x;exact u h (by omega)
    exact g _ (by omega) _ (by omega)

theorem exhausted (q : Label m) (b : Nat) :
    ∃ k, ∀ h, k≤h → batch q b h=[] := by
  let P (x y h : Nat) :=
    (First.batch q h).filter (enabled (m:=m) ⟨q,x,y⟩ m q)=[]
  have f (x : Nat) : ∃ k, ∀ y<b, ∀ h, k≤h → P x y h :=
    common b (fun y _ => First.Resident.last_depth ⟨q,x,y⟩)
  have u (x : Nat) : ∃ k, ∀ h, k≤h → ∀ y<b, P x y h := by
    obtain ⟨k,e⟩ := f x
    exact ⟨k,fun h l y v => e y v h l⟩
  obtain ⟨k,z⟩ := common b (P:=fun x h => ∀ y<b, P x y h) (fun x _ => u x)
  refine ⟨k,fun h l => List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro w a
  obtain ⟨v,e⟩ := List.mem_filter.mp a
  obtain ⟨x,i,y,j,g⟩ := allowed_iff.mp e
  have t := z x i h l y j
  exact List.eq_nil_iff_forall_not_mem.mp t w (List.mem_filter.mpr ⟨v,g⟩)

theorem idle_tail (q : Label m) (b : Nat) :
    ∃ k, ∀ i, k≤i → atSlot q b i=none := by
  obtain ⟨h,g⟩ := exhausted q b
  refine ⟨count q b h,fun i l => ?_⟩
  obtain ⟨j,a,c⟩ := locate q b i
  have u : h≤j := by
    by_cases e : j<h
    · have := mono q b (i:=j+1) (j:=h) (by omega)
      omega
    omega
  have v := blank q b j
  rw [more,g _ u,List.length_nil] at c
  rw [g _ u,List.length_nil,Nat.add_zero] at v
  rwa [show i=count q b j by omega]

def code (p : Table m) (s : State m) (b k : Nat) :=
  bits (wire (input p s b)) (13*k)

theorem implemented (u : Nat → Trial) {k : Nat} (g : ∀ i, k≤i → (u i).on=false) :
    Stream.encode.row (bits (wire u) (13*k))=board u := by
  rw [finitely_active u g]
  let v := bits (wire u) (13*k)
  funext i
  apply west (n:=(-i).toNat+1) _ _ i (by omega)
  · intro j l
    rw [Stream.prescribe_right _ _ j l]
    exact (Stream.stream v).1 j l
  intro t _
  rw [Stream.prescribe_trace]
  exact (Stream.stream v).2 t

theorem finite (q : Label m) (b : Nat) :
    ∃ k, ∀ (p : Table m) (s : State m), s.pc=q →
      Stream.encode.row (code p s b k)=initial p s b := by
  obtain ⟨k,u⟩ := idle_tail q b
  refine ⟨k,fun p s e => implemented (input p s b) (k:=k) ?_⟩
  intro i l
  rw [input,e,u _ l]
  rfl

theorem same_width (q : Label m) (b : Nat) :
    ∃ k, ∀ (p : Table m) (s : State m), s.pc=q → covers s b →
      (code p s b k).length=13*k ∧
      (Stream.encode.data (code p s b k)).length=52*k+1 ∧
      (simulation p).Rel s (Stream.encode.row (code p s b k)) ∧
      (Halts (Two.step p) (stopped p) s ↔ detector.eventually (Stream.encode.row (code p s b k))) := by
  obtain ⟨k,h⟩ := finite q b
  refine ⟨k,fun p s e l => ?_⟩
  rw [h p s e]
  have a : (code p s b k).length=13*k := by simp [code,bits]
  refine ⟨a,?_,launch p s l,any p s b l⟩
  simp only [Stream.encode,List.length_ofFn,a]
  omega

end Rule30.Two.Column.Path
