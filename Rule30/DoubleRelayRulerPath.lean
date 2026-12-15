import Rule30.DoubleRelayRulerRead

/-!
All ordinary instruction labels and both numerical registers agree at
every tick with the binary division machine. Both constructions reach
the terminal check after the same number of ticks. Padding may differ.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up parity result inverse phase pointer physical checkpoint pass found)
open Choice (board center)
open Choice.Index (tag)
open Ferry (Valid)
open RelayTrack (Matches)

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
    exact ⟨_,⟨rfl,by rw [pair,Bool.xor_false];exact RelayTrack.compiled mask (up x y) (up y x) g⟩,valid,rfl,rfl⟩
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
      checkpoint (phase x y (t/1040)) (pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤slots x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨r,v,w,_,h⟩ := atPass x y g k p
  have a : Matches mask (up x y) (up y x) g (1040*k+u) (run (install x y g) t) := by
    rw [← eq];exact fun _ _ => rfl
  rw [launch,observed a l (by omega) (by omega)]
  have e : run (install x y g) t=run (board r (slots x y-k) (padding x y)) u := by
    rw [eq,run_add,h]
  rw [e]
  exact v.located w u (by omega) l

variable {x y b : Nat} {a : Stage}

theorem arrive (p : Stage.Legal (gap x y) a) (q : Stage.Later a) (g : Bool) :
    ∃ r, Ready r a.left (gap x y) a (result x y g ^^ parity a.magnitude) (padding x y) ∧
      Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) ∧
      run (install x y g) (1040*pass x y a)=board r a.left (padding x y) := by
  obtain ⟨_,u,e⟩ := found p q
  have w := atPass x y g (pass x y a) (by unfold pass;omega)
  rw [u,e] at w
  obtain ⟨r,v,t,l,k⟩ := w
  rw [q.recover _ _ l] at v
  exact ⟨r,v,t,k⟩

theorem agreement (x y : Nat) (g : Bool) {t b u : Nat} (ht : t≤1040*slots x y+8)
    (hb : tag (extent x y)+t≤b) (hu : tag (RelayBits.extent x y)+t≤u) :
    current (run (install x y g) t) b=RelayBits.current (run (RelayBits.install x y g) t) u := by
  rw [← launch,← RelayBits.launch,RelayRuler.exact _ _ _ ht hb,RelayBits.exact _ _ _ ht hu]

theorem exhaustive (s : Nat → Bool) (n p : Nat) (g : Bool)
    (b : Nat) (hb : tag (extent (RelayBits.x s n p) (RelayBits.y s n p))+
      ↑(1040*slots (RelayBits.x s n p) (RelayBits.y s n p)+8:Nat)≤b) :
    let a := RelayBits.x s n p
    let d := RelayBits.y s n p
    let z := install a d g
    ∀ t≤1040*slots a d+8, ∀ c : Config RelayBits.PC, c.pc=.branch →
      (current (run z t) b=some c ↔
       ∃ i≤n, t=1040*(slots a d-2*RelayBits.code s i)+4 ∧ c=RelayBits.branch (RelayBits.code s i) (s i)) := by
  intro a d z t ht c hc
  let u := (tag (RelayBits.extent a d)).toNat+1040*slots a d+8
  have h : tag (RelayBits.extent a d)+↑(1040*slots a d+8:Nat)≤u := by unfold u;omega
  unfold z
  rw [agreement a d g ht (b:=b) (u:=u) (by unfold a d at *;omega) (by omega)]
  exact RelayBits.exhaustive s n p g u h t ht c hc

theorem detector_same (x y : Nat) (g : Bool) :
    Feedback.Wall.detector.eventually (install x y g) ↔
      Feedback.Wall.detector.eventually (RelayBits.install x y g) := by
  rw [← launch,← RelayBits.launch,← correct,← RelayBits.correct]

theorem separates (p m : Nat) (g : Bool) (pos : 0<p) :
    ∃ n≥m, ¬(Feedback.Wall.detector.eventually (install 0 n g) ↔
      Feedback.Wall.detector.eventually (install 0 (n+p) g)) := by
  obtain ⟨n,l,h⟩ := RelayBits.separates p m g pos
  exact ⟨n,l,by rw [detector_same,detector_same];exact h⟩

end Rule30.Two.RelayRuler
