import Rule30.CompassBellApertureSevenCircuitLoop

/-!
The prepared output selector preserves the moving interaction and
its independent single-cell diagnostics up to the common read tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open PairGate (Gate eval)

theorem delay_add (r : Rail) (d n k : Nat) :
    delayRail r d (n+k)=delayRail (delayRail r (d+n) k) d n := by
  induction n generalizing d with
  | zero => simp [delayRail]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega,delayRail,ih,delayRail,
      show d+1+n=d+(n+1) by omega]

def Common (x y : Row) (t : Nat) :=
  ∀ i≤t,∀ j : Int,0≤j → (0<j ∨ i<t) → run x i j=run y i j

theorem shared (n : Nat) (g : Gate) (a b : Bool) :
    Common (initial n g a b) (flight n a b) (time n) := by
  intro i p j u v
  let r := delayRail (reader g) (0+i) (time n-i)
  have s := prelude r (d:=0) (standard n a b)
    (n:=i) (fun k l => (information n a b).1 k (by omega))
  have eq : initial n g a b=paste (delayRail r 0 i) (flight n a b) := by
    unfold initial r
    rw [←delay_add,Nat.add_sub_of_le p]
  rw [eq,s.eq,paste]
  by_cases h : 0<j
  · exact if_neg (by omega)
  rw [show j=0 by omega,if_pos (by decide)]
  have w : Live i (run (flight n a b) i) :=
    ⟨naturalLeft (standard n a b) (fun k l => (information n a b).1 k (by omega)),
      (information n a b).1 i (by omega)⟩
  rw [centerBit w]
  unfold r
  rw [Nat.zero_add,show time n-i=time n-i-1+1 by omega,delayRail]
  rfl

theorem Common.suffix {s y : Row} {t n d : Nat} (h : Common s y t) (u : n+d≤t) :
    Common (run s n) (run y n) d := by
  intro i p j a b
  rw [←run_add,←run_add]
  exact h _ (by omega) j a (by omega)

theorem Common.edited {s y : Row} {t : Nat} (h : Common s y t)
    (x : Int) (f : Bool) (j : Int) (p : 0<j) (q : (t:Int)<j+x) :
    run (change s x f) t j=run (change y x f) t j := by
  have far (s : Row) (n : Nat) (l : (n:Int)<x) :
      run (change s x f) n 0=run s n 0 := by
    apply cone (m:=n) _ _ _ (by omega)
    intro i u
    cases f <;> simp [change,flip,show i≠x by omega]
  have eq (n : Nat) (u : n≤t) (k : Int) (l : 0≤k)
      (v : 0<k ∨ n<t) (w : (n:Int)<k+x) :
      run (change s x f) n k=run (change y x f) n k := by
    induction n generalizing k with
    | zero =>
      have a : s k=y k := h 0 u k l v
      cases f <;> simp [run,change,flip,a]
    | succ n ih =>
      by_cases g : k=0
      · subst k
        rw [far _ _ (by omega),far _ _ (by omega)]
        exact h _ u _ l v
      rw [run,run,step,step,
        ih (by omega) _ (by omega) (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega) (by omega)]
  exact eq t (Nat.le_refl t) j (by omega) (.inl p) q

theorem installed (N n : Nat) (g : Gate) (a b : Bool) (u : n<N) (k : Slot) :
    Interaction (initial N g a b) n (N-n-1) k a b := by
  have h := (chain N a b).2.1 n u k
  have d : instant n k.val+duration k≤time N := by
    rw [timeStep]
    exact Nat.le_trans (finishes n k) (by unfold time;omega)
  have c := shared N g a b
  have w (r i : Nat) : 0<contact r i := by unfold contact;omega
  constructor
  · rw [c _ (by omega) _ (Int.le_of_lt (w _ _)) (.inl (w _ _))]
    exact h.current
  intro f
  rw [(c.suffix d).edited _ _ _ (w _ _) ?_]
  · exact h.next f
  have z : duration k<offset k.val+offset (k.val+1)+2 :=
    (show ∀ s : Slot,duration s<offset s.val+offset (s.val+1)+2 by decide +kernel) k
  unfold contact;omega

theorem programmable (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ N a b,
      let s := (install N g).row [a,b]
      Result s (p a b) (time N+49) ∧
      (∀ n<N, ∀ k,Interaction s n (N-n-1) k a b) ∧
      run s (time N) 15=first a b ∧ run s (time N) 16=second a b := by
  obtain ⟨g,q⟩ := every p
  refine ⟨g,?_⟩
  intro N a b
  refine ⟨(q N a b).1,?_⟩
  rw [wired]
  exact ⟨fun n h k => installed N n g a b h k,
    (writes N g a b).1,(writes N g a b).2.1⟩

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
